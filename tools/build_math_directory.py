#!/usr/bin/env python3
"""Build the Proof Archive directories from math-proof.html.

The directory lists every proof title under its subfield; subfields start collapsed. Titles, subfields,
badges and Lean status are read from math-proof.html, so that page remains the
single source of truth; rerun this script whenever it changes.

File each manuscript under its central subject. If no folder fits, add a new
topic in the research index, even for a single paper. Keep named games in
their own folders and match the subfield in Selected Results where applicable.

    python3 tools/build_math_directory.py path/to/math-proof.html

Writes the directories and synchronizes the displayed archive and Kill Count
totals. Run with --check to verify the published files.
New entries receive the Eastern date of the build that registers them.
"""
import argparse
import html
import json
import re
from datetime import date, datetime
from pathlib import Path
from zoneinfo import ZoneInfo

HERE = Path(__file__).resolve().parent.parent
PROOF_PAGE = 'math-proof.html'
PUBLICATION_DATES = HERE / 'tools/math_publication_dates.json'
LEAN_VERIFIED = {
    'All stated results checked',
    'Main theorem checked',
    'Exact theorem checked by Lean native replay',
    'Exact infinite result checked by Lean native replay',
}


def attributes(tag):
    return {name: html.unescape(value) for name, value in re.findall(r'([\w-]+)="([^"]*)"', tag)}


def text(fragment):
    return html.unescape(re.sub(r'<[^>]+>', '', fragment)).strip()


def read_archive(source):
    """Return the titlebar, footer and the list of entries of math-proof.html."""
    titlebar = re.search(r'<header class="titlebar">.*?</header>', source, re.S).group(0)
    footer = re.search(r'<footer>.*?</footer>', source, re.S).group(0)
    records = {}
    for match in re.finditer(r'<section\b([^>]*\bclass="proof\b[^>]*)>', source):
        record = attributes(match.group(1))
        identifier = record['id']
        if identifier in records:
            raise SystemExit(f'Duplicate proof record: {identifier}')
        records[identifier] = record
    index = re.search(r'<nav aria-label="Research index".*?</nav>', source, re.S).group(0)
    entries = []
    for group in re.finditer(r'<details>(.*?)</details>', index, re.S):
        subfield = text(re.search(r'class="subfield-name">(.*?)</span>', group.group(1), re.S).group(1))
        for link in re.finditer(r'<a\b([^>]*)>(.*?)</a>', group.group(1), re.S):
            identifier = attributes(link.group(1))['href'].lstrip('#')
            inner = link.group(2)
            title = re.search(r'<span class="proof-title">(.*?)(?:<span\b|</span>)', inner, re.S).group(1)
            status = re.search(r'class="record-status"[^>]*>(.*?)</', inner, re.S)
            note = re.search(r'<small class="novelty-note">(.*?)</small>', inner, re.S)
            entries.append({
                'id': identifier,
                'subfield': subfield,
                'title': text(title),
                'pdf': records[identifier].get('data-pdf'),
                'priority': 'priority-badge' in inner,
                'luminal': records[identifier].get('data-partnership') == 'luminal',
                'erdos': records[identifier].get('data-topic') == 'erdos',
                'novel': 'novelty-star' in inner,
                'lean': records[identifier].get('data-lean-status') in LEAN_VERIFIED,
                'status': text(status.group(1)) if status else '',
                'note': text(note.group(1)) if note else '',
            })
    indexed_ids = {entry['id'] for entry in entries}
    if len(indexed_ids) != len(entries) or indexed_ids != records.keys():
        raise SystemExit('The research index must link to every proof record exactly once')
    return titlebar, footer, entries


def read_priority_kills(kill_page):
    """Read only the ranked refutations from the board."""
    literal = re.search(r'^const KILLS = \[\s*$(.*?)^\];', kill_page, re.S | re.M)
    if not literal:
        raise SystemExit('Cannot read the Kill Count rows')
    rows = re.split(r'^  \{ group: "([^"]+)",', literal[1], flags=re.M)
    if len(rows) == 1 and literal[1].strip():
        raise SystemExit('Cannot read the Kill Count row groups')
    return [body for group, body in zip(rows[1::2], rows[2::2]) if group == 'priority']


def sync_count(page, count, *patterns):
    for pattern in patterns:
        page, replaced = re.subn(pattern, lambda match: f'{match[1]}{count}{match[2]}', page)
        if replaced != 1:
            raise SystemExit(f'Expected one count display matching {pattern}')
    return page


KILL_COUNT_HEADER = r'(<a class="kill-count-link"[^>]*>KILL COUNT: )[0-9]+(</a>)'


def luminal_stats(entries, priority_rows):
    """Count archive proofs and Kill Count rows credited to Luminal."""
    funded = {entry['id']: entry for entry in entries if entry['luminal']}
    priority = {identifier for identifier, entry in funded.items() if entry['priority']}

    disproved_entries = set()
    disproved = 0
    for row in priority_rows:
        links = re.search(r'\blinks: \[([^\]]*)\]', row)
        identifiers = set(re.findall(r'\bslug: "([^"]+)"', links[1])) if links else set()
        if not identifiers:
            raise SystemExit('A priority Kill Count row has no proof slug')
        credited = identifiers & funded.keys()
        if credited:
            disproved += 1
            disproved_entries.update(credited)

    return {
        'disproved': disproved,
        'priority': len(priority),
        'subfields': len({funded[identifier]['subfield'] for identifier in priority | disproved_entries}),
    }


def check_review(entries, review, selected):
    """Require archive and Selected badges to match the reviewed rows by proof ID."""
    labels = {'priority': (True, True), 'novel': (False, True), 'unmarked': (False, False)}
    reviewed = {}
    for group, flags in labels.items():
        section = re.search(rf'<section aria-labelledby="{group}">(.*?)</section>', review, re.S)
        if not section:
            raise SystemExit(f'Missing review section: {group}')
        ids = re.findall(r'<tr\b[^>]*\bid="([^"]+)"', section[1])
        for identifier in ids:
            if identifier in reviewed:
                raise SystemExit(f'Duplicate review: {identifier}')
            reviewed[identifier] = flags
        for tag, attr in [('a', 'href="#'), ('h2', 'id="')]:
            heading = re.search(rf'<{tag} {attr}{group}">(.*?)</{tag}>', review, re.S)
            if not heading or not text(heading[1]).endswith(f'({len(ids)})'):
                raise SystemExit(f'Expected {len(ids)} in the review {group} {tag}')

    stars = sum(novel for _, novel in reviewed.values())
    trophies = sum(priority for priority, _ in reviewed.values())
    summary = (f'Of the {len(reviewed)} archive entries reviewed, {stars} carry a star '
               f'and {trophies} of those also carry a trophy')
    if summary not in text(review):
        raise SystemExit(f'Stale review summary. Expected: {summary}')

    archive = {e['id']: (e['priority'], e['novel']) for e in entries}
    mismatches = [key for key in reviewed.keys() | archive.keys()
                  if reviewed.get(key) != archive.get(key)]
    if mismatches:
        raise SystemExit('Reconcile math-proof.html with math-proof-priority.html for: ' +
                         ', '.join(sorted(mismatches)))

    # Selected Results has a curated subset with its own embedded badge flags.
    results = selected.split('const RESULTS = [', 1)[-1].split('];', 1)[0]
    items = re.split(r'^\s*"?slug"?:\s*"([^"]+)"', results, flags=re.M)
    if len(items) == 1:
        raise SystemExit('Cannot read Selected Results badges')
    fields = {entry["id"]: entry["subfield"] for entry in entries}
    for identifier, item in zip(items[1::2], items[2::2]):
        field = re.search(r'^\s*"?subfield"?:\s*"([^"]+)"', item, re.M)
        if not field or fields.get(identifier) != field[1]:
            raise SystemExit(f'Reconcile Selected Results subfield with the archive for: {identifier}')
        flags = re.findall(r'^\s*"?(priority|novel)"?:\s*(true|false)', item, re.M)
        badges = {key: value == 'true' for key, value in flags}
        if identifier not in reviewed or (badges.get('priority'), badges.get('novel')) != reviewed[identifier]:
            raise SystemExit(f'Reconcile Selected Results badges with the review for: {identifier}')


def check_proof_links(entries, pages):
    targets = {'daily-progress', 'selected'} | {entry['id'] for entry in entries}
    route_href = r'''href=["'](?:https://jacobbudnitz\.com)?/mathematics/([a-z0-9-]+)(?=[/?#"'])'''
    for path, page in pages:
        missing = set(re.findall(route_href, page)) - targets
        if missing:
            raise SystemExit(f'{path} links to missing proof routes: {", ".join(sorted(missing))}')


def title_key(title):
    return re.sub(r'^(an?|the)\s+', '', title.casefold())


def slug(name):
    return 'subfield-' + re.sub(r'[^a-z0-9]+', '-', name.lower()).strip('-')


def entry_html(entry, *, last):
    flags = ''.join(f' data-{key}' for key in ('priority', 'novel', 'luminal', 'lean', 'erdos') if entry[key])
    if last:
        flags += ' data-last'
    tooltip = f' title="{html.escape(entry["note"])}"' if entry['note'] else ''
    title = entry["title"].removesuffix(" — Work in progress")
    icon = 'work-icon' if entry['status'] or title != entry['title'] else 'paper-icon'
    marks = ''
    if entry['status']:
        marks += f'<small class="entry-status">{html.escape(entry["status"])}</small>'
    if entry['priority']:
        marks += '<span aria-label="Likely priority" class="priority-badge" role="img" title="Likely priority">🏆</span>'
    if entry['novel']:
        marks += '<span aria-label="Likely novel contribution" class="novelty-star" role="img" title="Likely novel contribution">★</span>'
    if marks:
        marks = f'<span class="entry-marks">{marks}</span>'
    return (f'<li{flags}><a href="/mathematics/{entry["id"]}"{tooltip}>'
            f'<span aria-hidden="true" class="pixel {icon}"></span>'
            f'<span class="entry-title">{html.escape(title)}</span>{marks}</a></li>')


def topic_note(note):
    links = ' · '.join(f'<a href="{html.escape(url)}">{html.escape(label)}</a>'
                       for label, url in note['sources'])
    body = ''.join(f'<p>{html.escape(p)}</p>' for p in note['paragraphs'])
    if note['id'] == 'void-expansion':
        board = ('<svg viewBox="0 0 280 70" role="img" width="100%" '
                 'aria-label="Blue stone, gap A, gap B, red stone">'
                 '<path d="M1 1H279V69H1Z M70 1V69 M140 1V69 M210 1V69" fill="white" stroke="#61758c"/>'
                 '<circle cx="35" cy="35" r="23" fill="#215aa3"/><circle cx="245" cy="35" r="23" fill="#ac3436"/>'
                 '<g text-anchor="middle" font-size="19"><text x="105" y="42">A</text>'
                 '<text x="175" y="42">B</text></g></svg>')
        body = body.replace('</p>', '</p>' + board, 1)
    return (f'<details class="topic-note" id="note-{note["id"]}">'
            f'<summary><small>Research note</small> {html.escape(note["title"])}</summary>'
            f'<div><time datetime="{note["date"]}">{note["date"]}</time>{body}'
            f'<p class="note-sources">{links}</p></div></details>')


def directory_html(entries, publication_dates=None):
    daily = publication_dates is not None
    grouped = {}
    for entry in entries:
        key = publication_dates[entry['id']] if daily else entry['subfield']
        grouped.setdefault(key, []).append(entry)
    notes = {}
    if not daily:
        seen = set()
        for note in json.loads((HERE / 'tools/topic_notes.json').read_text(encoding='utf-8')):
            if note['id'] in seen or not re.fullmatch('[a-z0-9-]+', note['id']):
                raise ValueError(f'Invalid or duplicate topic note: {note["id"]}')
            seen.add(note['id'])
            grouped.setdefault(note['folder'], [])
            notes.setdefault(note['folder'], []).append(topic_note(note))
    groups = []
    list_tag = 'ol' if daily else 'ul'
    for key in sorted(grouped, key=str.casefold, reverse=daily):
        name, identifier = key, slug(key)
        if daily:
            day = date.fromisoformat(key)
            name = f'{day:%B} {day.day}, {day.year}'
            identifier = f'day-{key}'
        members = sorted(grouped[key], key=lambda entry: title_key(entry['title']))
        rows = '\n'.join(entry_html(entry, last=index == len(members) - 1)
                         for index, entry in enumerate(members))
        extra = notes.get(key, [])
        count = str(len(members)) if members else ''
        if extra:
            count += (' + ' if count else '') + str(len(extra)) + (' note' if len(extra) == 1 else ' notes')
        papers = f'<{list_tag}>\n{rows}\n</{list_tag}>\n' if rows else ''
        groups.append(
            f'<details class="subfield" id="{identifier}">\n'
            f'<summary><span aria-hidden="true" class="pixel folder-icon"></span>'
            f'<span class="subfield-name">{html.escape(name)}</span>'
            f'<span class="item-count">({count})</span></summary>\n'
            + papers + ''.join(extra) + '</details>')
    half = (len(groups) + 1) // 2
    columns = ('\n'.join(groups[:half]), '\n'.join(groups[half:]))
    return '\n'.join(f'<div class="directory-column">\n{rows}\n</div>'
                     for rows in columns), len(grouped)


LUMINAL_DIALOG = """<dialog class="window" id="luminal-announcement" aria-labelledby="luminal-headline" aria-describedby="luminal-copy">
<div class="titlebar"><span>Announcement</span><button class="luminal-close" type="button" aria-label="Close" autofocus>✕</button></div>
<div class="luminal-body">
<h2 id="luminal-headline"><span>Now partnered with</span><span class="luminal-brand"><a class="luminal-wordmark" href="https://www.luminal.com/" target="_blank" rel="noopener" aria-label="Luminal"><span class="luminal-dot" aria-hidden="true"></span>LUMINAL</a>!</span></h2>
<p id="luminal-copy">Luminal's compute grant has disproved <strong data-luminal="disproved">{disproved}</strong> published <span data-luminal-label="disproved">{claim_label}</span><br/>
and generated <strong data-luminal="priority">{priority}</strong> likely first priority <span data-luminal-label="priority">{proof_label}</span> across <strong data-luminal="subfields">{subfields}</strong> <span data-luminal-label="subfields">{field_label}</span> <span class="luminal-elapsed">in <strong id="luminal-clock">00:00:00:00</strong></span></p>
<div class="luminal-buttons">
<a href="https://www.luminal.com/" target="_blank" rel="noopener">Learn more about Luminal</a>
</div>
</div>
</dialog>"""


LUMINAL_STYLESHEET = '<link href="/css/luminal-popup.css?v=3" rel="stylesheet"/>'
LUMINAL_SCRIPT = '<script defer="" src="/luminal-popup.js?v=2"></script>'


def luminal_dialog(stats):
    return LUMINAL_DIALOG.format(
        **stats,
        claim_label='conjecture or theorem' if stats['disproved'] == 1 else 'conjectures and theorems',
        proof_label='proof' if stats['priority'] == 1 else 'proofs',
        field_label='subfield' if stats['subfields'] == 1 else 'subfields',
    ) + '\n'


def build_selected_popup(page, stats):
    """Update only the managed announcement regions in Selected Results."""
    for region, content in (
        ('stylesheet', LUMINAL_STYLESHEET),
        ('dialog', luminal_dialog(stats) + LUMINAL_SCRIPT),
    ):
        start = f'<!-- Luminal announcement {region}: start -->'
        end = f'<!-- Luminal announcement {region}: end -->'
        page, replaced = re.subn(
            re.escape(start) + r'.*?' + re.escape(end),
            lambda _: f'{start}\n{content}\n{end}', page, flags=re.S,
        )
        if replaced != 1:
            raise SystemExit(f'Selected Results must have one Luminal announcement {region} region')
    return page


PAGE = '''<!DOCTYPE html>

<html lang="en">
<head>
<meta charset="utf-8"/><meta content="width=device-width, initial-scale=1" name="viewport"/>
<title>{page_title} — Jacob Budnitz</title>
<meta content="A directory of mathematical proofs by Jacob Budnitz, arranged by {group_label}, with manuscripts and verification files." name="description"/>
{head}
</head>
<body>
<main class="desktop">
<div class="window">
{titlebar}
<div class="content">
<div class="directory-view">
<section aria-label="Proof directory" id="directory">
<div class="directory-tools" hidden>
<form id="directory-search" role="search"><label class="visually-hidden" for="directory-query">Search titles</label><input autocomplete="off" id="directory-query" placeholder="Search titles" spellcheck="false" type="search"/></form>
<div aria-label="Filter proofs" class="index-filters" role="group"><button aria-pressed="false" class="index-filter directory-button" data-filter="priority" title="Likely first public result for the claim described in the entry" type="button"><span aria-hidden="true" class="priority-badge">🏆</span> Priority ({priority})</button><button aria-pressed="false" class="index-filter directory-button" data-filter="novel" title="Likely original result, proof or construction described in the entry" type="button"><span aria-hidden="true">★</span> Novel ({novel})</button><button aria-pressed="false" class="index-filter directory-button" data-filter="lean" title="All stated results or main theorem checked in Lean, including exact native replay" type="button">Lean Verified ({lean})</button><button aria-pressed="false" class="index-filter directory-button" data-filter="luminal" title="Proofs assisted by Luminal compute" type="button"><svg aria-hidden="true" width="17" height="16" viewBox="0 0 13 13"><circle cx="6.5" cy="6.5" r="5" fill="#3c9a5f" stroke="#a9d3b6" stroke-width="2"/></svg> Luminal ({luminal})</button><button aria-pressed="false" class="index-filter directory-button" data-filter="erdos" title="Papers on Erdős problems" type="button">Erdős ({erdos})</button></div>
<button class="directory-button" id="directory-toggle" type="button">Expand all</button>
</div>
<nav aria-label="Proofs by {group_label}" class="directory-list" data-group-label="{group_label}">
{directory}
</nav>
<p hidden id="directory-empty">No matching titles. <button class="directory-button" id="directory-reset" type="button">Show all titles</button></p>
</section>
</div>
</div>
{footer}
</div>
</main>
{announcement}{scripts}
</body></html>
'''


def build(source, archive, publication_dates=None, *, stats=None):
    titlebar, footer, entries = archive
    daily = publication_dates is not None
    group_label = 'day' if daily else 'subfield'
    page_title = 'Daily Progress' if daily else 'Mathematics'
    path = '/mathematics/daily-progress/' if daily else '/mathematics'
    directory, group_count = directory_html(entries, publication_dates)
    summary = f'{len(entries)} titles in {group_count} {group_label}s'
    footer, replaced = re.subn(r'<span[^>]*id="file-status"[^>]*></span>',
                              f'<span id="file-status" role="status">{summary}</span>',
                              footer, count=1)
    if not replaced:
        raise SystemExit('the footer of the source page has no #file-status span')
    current_href = '/mathematics/daily-progress/' if daily else '/mathematics'
    footer = footer.replace(f'<a href="{current_href}">', f'<a aria-current="page" href="{current_href}">', 1)
    stylesheet = re.search(r'<link href="css/math-proof\.css[^"]*" rel="stylesheet"/>', source).group(0)
    cursor = re.search(r'<script defer="" src="math-proof-cursor\.js[^"]*"></script>', source).group(0)
    titlebar = titlebar.replace('<a class="directory-control" href="/mathematics">Directory</a>',
                                '<a class="directory-control" href="/mathematics/selected/">Selected</a>')
    if daily:
        titlebar = titlebar.replace('Proof Archive</h1>', 'Daily Progress</h1>')
    head = (f'<link href="https://jacobbudnitz.com{path}" rel="canonical"/>'
            '<link href="images/favicon.ico" rel="icon"/>\n'
            f'{stylesheet}\n<link href="css/math-directory.css?v=erdos-filter-1" rel="stylesheet"/>')
    scripts = f'<script defer="" src="math-directory.js?v=erdos-filter-1"></script>\n{cursor}'
    if daily:
        head += '\n<link href="css/math-progress-charts.css?v=progress-charts-1" rel="stylesheet"/>'
        scripts = scripts.replace(cursor, f'<script defer="" src="math-progress-charts.js?v=progress-charts-1"></script>\n{cursor}')
    announcement = ''
    if stats is not None and not daily:
        head += '\n' + LUMINAL_STYLESHEET
        scripts += '\n' + LUMINAL_SCRIPT
        announcement = luminal_dialog(stats)
    counts = {key: sum(entry[key] for entry in entries) for key in ('priority', 'novel', 'luminal', 'lean', 'erdos')}
    page = PAGE.format(head=head, titlebar=titlebar, footer=footer, directory=directory,
                       scripts=scripts, announcement=announcement, page_title=page_title, group_label=group_label, **counts)
    page = re.sub(r'(\b(?:href|src)=")([\w.-]+(?:/|\.html|\.js))', r'\1/\2', page)
    return '<!-- Generated by tools/build_math_directory.py -->\n' + page, summary


PROOF_ROUTE_PAGE = '''<!-- Generated by tools/build_math_directory.py -->
<!DOCTYPE html>

<html lang="en">
<head>
<meta charset="utf-8"/><meta content="width=device-width, initial-scale=1" name="viewport"/>
<title>{title} — Mathematics — Jacob Budnitz</title>
<meta content="{description}" name="description"/>
<link href="{canonical_url}" rel="canonical"/>
<meta content="{title}" property="og:title"/>
<meta content="{description}" property="og:description"/>
<meta content="{canonical_url}" property="og:url"/>
<meta content="article" property="og:type"/>
<link href="/images/favicon.ico" rel="icon"/>
{stylesheet}
</head>
<body>
<main class="desktop">
<div class="window content">
<h1>{title}</h1>
<p id="proof-route-status" role="status"></p>
{credit}<p>{paper_link} · <a href="/mathematics/">Proof Archive</a></p>
</div>
</main>
<script data-proof-id="{proof_id}" src="/math-proof-route.js?v=math-routes-2"></script>
</body></html>
'''


def build_proof_route(source, entry):
    stylesheet = re.search(r'<link href="css/math-proof\.css[^"]*" rel="stylesheet"/>', source).group(0)
    stylesheet = stylesheet.replace('href="css/', 'href="/css/', 1)
    origin = re.search(r'<link href="(https?://[^/]+)/', source).group(1)
    canonical_url = f'{origin}/mathematics/{entry["id"]}'
    description = entry['note'] or f'Mathematical proof by Jacob Budnitz in {entry["subfield"]}: {entry["title"]}.'
    if entry['pdf']:
        pdf_url = html.escape('/' + entry['pdf'].lstrip('/'))
        paper_link = f'<a id="proof-route-pdf" href="{pdf_url}">Open PDF</a>'
    else:
        paper_link = f'<a href="/{PROOF_PAGE}#{html.escape(entry["id"])}">Open archive entry</a>'
    credit = ""
    if entry['id'] == 'boolean-quotients':
        credit = '<p><a href="https://isitsolved.com/journal/d52116160e30">AE Studio gave an earlier proof</a> on December 18, 2026.</p>'
    return PROOF_ROUTE_PAGE.format(
        title=html.escape(entry['title']),
        description=html.escape(description),
        proof_id=html.escape(entry['id']),
        canonical_url=html.escape(canonical_url),
        credit=credit,
        paper_link=paper_link,
        stylesheet=stylesheet,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('source', type=Path, help='path to math-proof.html')
    parser.add_argument('--check', action='store_true', help='fail if the published page is stale')
    arguments = parser.parse_args()
    source = arguments.source.read_text(encoding='utf-8')
    archive = read_archive(source)
    selected_path = HERE / 'mathematics/selected/index.html'
    selected = selected_path.read_text(encoding='utf-8')
    review_path = HERE / 'math-proof-priority.html'
    review = review_path.read_text(encoding='utf-8')
    lean_path = HERE / 'math-proof-lean.html'
    check_review(archive[2], review, selected)
    check_proof_links(archive[2], (
        (arguments.source, source),
        (review_path, review),
        (lean_path, lean_path.read_text(encoding='utf-8')),
        (selected_path, selected),
    ))
    dates = json.loads(PUBLICATION_DATES.read_text(encoding='utf-8'))
    new_ids = {entry['id'] for entry in archive[2]} - dates.keys()
    if new_ids:
        if arguments.check:
            raise SystemExit('Build the directories to register publication dates for: ' +
                             ', '.join(sorted(new_ids)))
        today = datetime.now(ZoneInfo('America/New_York')).date().isoformat()
        dates.update(dict.fromkeys(new_ids, today))

    kill_path = HERE / 'kill-count.html'
    kill_page = kill_path.read_text(encoding='utf-8')
    priority_kills = read_priority_kills(kill_page)
    kill_count = len(priority_kills)
    updated_board = sync_count(
        kill_page, kill_count,
        r'(id="kill-title" aria-label="Kill count: )[0-9]+(")',
        r'(id="count"[^>]*>)[0-9]+(</span>)',
        r'(id="tally"[^>]*>)[0-9]+( LIKELY PRIORITY</span>)',
    )
    updated_source = sync_count(source, kill_count, KILL_COUNT_HEADER)
    selected_with_kill_count = sync_count(
        selected, kill_count, KILL_COUNT_HEADER, r'(<span>Kill Count \()[0-9]+(\)</span>)',
    )
    for path, original, updated in (
        (kill_path, kill_page, updated_board),
        (arguments.source, source, updated_source),
        (selected_path, selected, selected_with_kill_count),
    ):
        if arguments.check and original != updated:
            raise SystemExit(f'{path} has a stale Kill Count. Expected {kill_count}. '
                             'Run python3 tools/build_math_directory.py math-proof.html')

    archive_count = len(archive[2])
    updated_selected = sync_count(
        selected_with_kill_count, archive_count,
        r'(title="Return to full )[0-9]+(-entry Proof Archive")',
        r'(<span>All )[0-9]+( Proofs</span>)',
        r'(<span>Proof Archive \()[0-9]+(\)</span>)',
        r'(id="file-status" role="status">[0-9]+ objects \(from )[0-9]+( in archive\)</span>)',
        r'(" \(from )[0-9]+( in archive\) · ")',
    )
    if arguments.check and selected_with_kill_count != updated_selected:
        raise SystemExit(f'Selected Results has a stale archive size. Expected {archive_count}. '
                         'Run python3 tools/build_math_directory.py math-proof.html')

    stats = luminal_stats(archive[2], priority_kills)
    stats_path = HERE / 'mathematics/luminal-stats.json'
    stats_content = json.dumps(stats, indent=2) + '\n'
    selected_with_popup = build_selected_popup(updated_selected, stats)
    if arguments.check and selected_with_popup != updated_selected:
        raise SystemExit('Selected Results announcement is stale. Run python3 tools/build_math_directory.py math-proof.html')
    if arguments.check:
        if not stats_path.exists() or stats_path.read_text(encoding='utf-8') != stats_content:
            raise SystemExit('mathematics/luminal-stats.json is stale. Run python3 tools/build_math_directory.py math-proof.html')

    if updated_source != source:
        archive = read_archive(updated_source)
    for relative_path, grouping in (
        ('mathematics/index.html', None),
        ('mathematics/daily-progress/index.html', dates),
    ):
        page, summary = build(updated_source, archive, grouping, stats=stats)
        output = HERE / relative_path
        if arguments.check:
            if not output.exists() or output.read_text(encoding='utf-8') != page:
                raise SystemExit(f'{relative_path} is stale. Run python3 tools/build_math_directory.py math-proof.html')
        else:
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_text(page, encoding='utf-8')
        print(f'{relative_path}: {summary}')

    if not arguments.check:
        stats_path.write_text(stats_content, encoding='utf-8')
        if updated_board != kill_page:
            kill_path.write_text(updated_board, encoding='utf-8')
        if updated_source != source:
            arguments.source.write_text(updated_source, encoding='utf-8')
        if selected_with_popup != selected:
            selected_path.write_text(selected_with_popup, encoding='utf-8')

    entries = archive[2]
    expected_subdirs = {'daily-progress', 'selected'} | {entry['id'] for entry in entries}
    math_dir = HERE / 'mathematics'
    # Dedicated publications can live alongside generated reader routes.
    # Only accept a registered article paired with its verification record.
    manifest = HERE / 'lean-verification/standalone-publications.json'
    if manifest.exists():
        for item in json.loads(manifest.read_text(encoding='utf-8'))['publications']:
            page = Path(item['page'])
            if len(page.parts) != 3 or page.parts[0] != 'mathematics':
                continue
            article = HERE / page
            if (page.name != 'index.html' or page.parent.name in expected_subdirs
                    or not article.is_file() or not article.with_name('lean-verification.json').is_file()):
                raise SystemExit(f'Invalid dedicated publication route: {page}')
            expected_subdirs.add(page.parent.name)
    if math_dir.exists():
        stale_subdirs = {child.name for child in math_dir.iterdir() if child.is_dir()} - expected_subdirs
        if stale_subdirs:
            message = 'Stale directories under mathematics/: ' + ', '.join(sorted(stale_subdirs))
            if arguments.check:
                raise SystemExit(message)
            print('WARNING:', message)

    for entry in entries:
        relative_path = f'mathematics/{entry["id"]}/index.html'
        page = build_proof_route(source, entry)
        output = HERE / relative_path
        if arguments.check:
            if not output.exists() or output.read_text(encoding='utf-8') != page:
                raise SystemExit(f'{relative_path} is stale. Run python3 tools/build_math_directory.py math-proof.html')
        else:
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_text(page, encoding='utf-8')
    print(f'mathematics/<id>/index.html: {len(entries)} proof routes')

    if new_ids:
        PUBLICATION_DATES.write_text(json.dumps(dates, indent=2, sort_keys=True) + '\n',
                                     encoding='utf-8')


if __name__ == '__main__':
    main()
