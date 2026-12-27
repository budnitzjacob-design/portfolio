"""Check that the public proof register describes the files about to be published."""
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import sys
from urllib.parse import urlsplit
from zipfile import ZipFile


class ProofIndex(HTMLParser):
    def __init__(self):
        super().__init__()
        self.entries = {}
        self.current = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'section' and 'proof' in attrs.get('class', '').split():
            ident = attrs['id']
            if ident in self.entries:
                raise ValueError(f'Duplicate proof entry {ident}')
            self.current = ident
            self.entries[ident] = (attrs, set())
        if self.current:
            links = self.entries[self.current][1]
            for key in ('data-pdf', 'data-source', 'data-lean-download', 'href'):
                url = urlsplit(attrs.get(key, '')).path
                if url.startswith(('manuscripts/', 'lean-verification/')):
                    links.add(url)

    def handle_endtag(self, tag):
        if tag == 'section':
            self.current = None


class CoverageTable(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows = {}
        self.current = None
        self.field = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'tr' and 'id' in attrs:
            self.current = attrs['id']
            if self.current in self.rows:
                raise ValueError(f'Duplicate coverage row {self.current}')
            self.rows[self.current] = {}
        if self.current:
            if tag == 'th':
                self.field = 'title'
            elif tag == 'td' and 'status' not in self.rows[self.current]:
                self.field = 'status'
            elif tag == 'span' and attrs.get('class') == 'scope':
                self.field = 'scope'

    def handle_endtag(self, tag):
        if tag in ('th', 'td', 'span', 'tr'):
            self.field = None
        if tag == 'tr':
            self.current = None

    def handle_data(self, data):
        if self.current and self.field:
            row = self.rows[self.current]
            row[self.field] = row.get(self.field, '') + data


class StandaloneLinks(HTMLParser):
    """Collect manuscript URLs actually published on a standalone page."""
    def __init__(self):
        super().__init__()
        self.links = set()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if key not in ("href", "src") or not value:
                continue
            url = urlsplit(value)
            if not url.scheme and not url.netloc and url.path.startswith("/manuscripts/"):
                self.links.add(url.path.lstrip("/"))


def standalone_publications(root, reviewed_hashes, archive_ids):
    """Pin hosted non-archive files without assigning a proof-review status."""
    manifest = root / "lean-verification/standalone-publications.json"
    if not manifest.exists():
        return {}
    receipt = json.loads(manifest.read_text(encoding="utf-8"))
    if receipt["kind"] != "standalone-publications":
        raise ValueError("Invalid standalone publication manifest")
    standalone = {}
    pages = set()
    for publication in receipt["publications"]:
        page = publication["page"]
        if (page in pages or Path(page).is_absolute() or ".." in Path(page).parts
                or not page.endswith("/index.html")
                or (page.startswith("mathematics/") and (
                    len(Path(page).parts) != 3 or Path(page).parent.name in archive_ids
                    or not (root / page).with_name("lean-verification.json").is_file()
                    or set(publication["file_sha256"]) != {
                        f"manuscripts/{Path(page).parent.name}.pdf",
                        f"manuscripts/sources/{Path(page).parent.name}.zip",
                    }))
                or publication["status"] != "Standalone publication; not reviewed in this proof-archive register"):
            raise ValueError(f"Invalid standalone publication page: {page}")
        pages.add(page)
        links = StandaloneLinks()
        links.feed((root / page).read_text(encoding="utf-8"))
        artifacts = publication["file_sha256"]
        # Some dedicated pages also pin their HTML and verification record.
        # Only that exact pair is allowed alongside the linked manuscripts.
        record = str(Path(page).with_name("lean-verification.json"))
        metadata = set(artifacts) - links.links
        if metadata and metadata != {page, record}:
            raise ValueError(f"Unexpected verification files for {page}")
        if not links.links <= artifacts.keys() or sum(p.endswith(".pdf") for p in artifacts) != 1:
            raise ValueError(f"Standalone publication artifacts differ from page: {page}")
        for path, digest in artifacts.items():
            if ((path not in metadata and (not path.startswith("manuscripts/")
                                            or Path(path).suffix not in {".pdf", ".zip", ".lean"}))
                    or ".." in Path(path).parts or path in standalone
                    or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest)):
                raise ValueError(f"Invalid standalone artifact: {path}")
            # A page retained after archive inclusion must pin the same edition.
            if path in reviewed_hashes and (not metadata or reviewed_hashes[path] != digest):
                raise ValueError(f"Conflicting published editions: {path}")
            standalone[path] = digest
    return standalone


def main(root):
    index = ProofIndex()
    index.feed((root / 'math-proof.html').read_text())
    with ZipFile(root / 'lean-verification/replay-record.zip') as archive:
        evidence = json.loads(archive.read('inventory.json'))
    # Single-paper supplements keep earlier replay archives unchanged.
    for path in sorted((root / "lean-verification/supplements").glob("*.json")):
        supplement = json.loads(path.read_text(encoding="utf-8"))
        entry = supplement["entry"]
        hashes = supplement["file_sha256"]
        if entry["id"] != path.stem or set(hashes) != set(entry["artifacts"]):
            raise ValueError(f"Invalid supplement: {path}")
        for archive, members in supplement.get("archive_member_sha256", {}).items():
            if archive not in hashes or not archive.endswith(".zip"):
                raise ValueError(f"Unknown source archive: {archive}")
            with ZipFile(root / archive) as package:
                for name, digest in members.items():
                    if sha256(package.read(name)).hexdigest() != digest:
                        raise ValueError(f"Changed archive member: {name}")
        if hashes.keys() & evidence["file_sha256"].keys():
            raise ValueError(f"Duplicate reviewed artifact in {path}")
        evidence["entries"].append(entry)
        evidence["file_sha256"].update(hashes)
    rows = {row['id']: row for row in evidence['entries']}
    if rows.keys() != index.entries.keys() or len(rows) != len(evidence['entries']):
        raise ValueError(f'Review new, removed or duplicate entries: {rows.keys() ^ index.entries.keys()}')
    table = CoverageTable()
    table.feed((root / 'math-proof-lean.html').read_text())
    if table.rows.keys() != rows.keys():
        raise ValueError('Coverage table and receipt have different entries')
    hashes = evidence['file_sha256']
    for ident, (attrs, links) in index.entries.items():
        row = rows[ident]
        if table.rows[ident] != {key: row[key] for key in ('title', 'status', 'scope')}:
            raise ValueError(f'Public coverage table differs for {ident}')
        if attrs.get('data-title', row['title']) != row['title']:
            raise ValueError(f'Title changed for {ident}')
        if (row['status'], row['scope']) != (attrs.get('data-lean-status'), attrs.get('data-lean-scope')):
            raise ValueError(f'Coverage statement differs for {ident}')
        if links != set(row['artifacts']) or any(path not in hashes for path in links):
            raise ValueError(f'Update the reviewed artifacts for {ident}')
    # Formatting editions retain the original replay and its historical hashes.
    # Bind each reviewed PDF/source pair to the original register before using
    # its new digest. This does not assign new proof statuses or replay results.
    edition_path = root / "lean-verification/manuscript-formatting-editions.json"
    if edition_path.exists():
        receipt = json.loads(edition_path.read_text(encoding="utf-8"))
        if receipt["kind"] != "formatting-only":
            raise ValueError("Invalid manuscript formatting receipt")
        seen = set()
        artifact_pairs = [(set(row["artifacts"])) for row in rows.values()]
        for edition in receipt["editions"]:
            pdf, source = edition["pdf"], edition["source"]
            pair = {pdf, source}
            if (not pdf.startswith("manuscripts/") or not pdf.endswith(".pdf")
                    or not source.startswith("manuscripts/sources/") or not source.endswith(".zip")
                    or not any(pair <= artifacts for artifacts in artifact_pairs)
                    or seen & pair):
                raise ValueError(f"Invalid formatting edition: {pdf}")
            for path, original, revised in (
                (pdf, edition["old_pdf_sha256"], edition["new_pdf_sha256"]),
                (source, edition["old_source_sha256"], edition["new_source_sha256"]),
            ):
                if hashes.get(path) != original:
                    raise ValueError(f"Formatting receipt does not match original review: {path}")
                if len(revised) != 64 or any(c not in "0123456789abcdef" for c in revised):
                    raise ValueError(f"Invalid reviewed edition digest: {path}")
                hashes[path] = revised
            seen.update(pair)
    standalone = standalone_publications(root, hashes, index.entries)
    publication_hashes = {**hashes, **standalone}
    suffixes = {'.pdf', '.zip', '.lean'}
    for path in (root / 'manuscripts').rglob('*'):
        if path.suffix in suffixes and path.relative_to(root).as_posix() not in publication_hashes:
            raise ValueError(f'Unreviewed manuscript or proof: {path}')
    for path, digest in publication_hashes.items():
        if sha256((root / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f'New version requires review: {path}')
    for result in evidence['module_results']:
        if result['compiler_exit'] or result['audit_exit'] or result['extra_axioms']:
            raise ValueError(f'Incomplete Lean replay: {result["module"]}')
    print(f'{len(rows)} archive entries match the reviewed versions of {len(hashes)} files.')
    print(f'{len(standalone)} standalone publication files match their dedicated-page manifest; no proof-archive review claimed.')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parents[1])
