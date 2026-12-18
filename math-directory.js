// Proof directory: title search and badge filters over a two-column folder tree.
// The list itself is static HTML, so every title is a plain link without this script.
// The block keeps these names out of the scope shared with other classic scripts.
{
const $ = selector => document.querySelector(selector);
const list = $('.directory-list');
const tools = $('.directory-tools');
const form = $('#directory-search');
const input = $('#directory-query');
const toggleAll = $('#directory-toggle');
const empty = $('#directory-empty');
const status = $('#file-status');
const columns = [...list.querySelectorAll('.directory-column')];
const filterButtons = [...tools.querySelectorAll('.index-filter')];
const activeFilters = new Set();
let revealingMatches = false;

// Fold case, accents and typographic punctuation so that "litt's" finds "Litt’s"
// and "thue-morse" finds "Thue–Morse".
function foldCharacter(character) {
  return character.normalize('NFKD').replace(/[̀-ͯ]/g, '')
    .replace(/[‘’]/g, "'").replace(/[‐-―]/g, '-').toLowerCase();
}
function fold(text) {
  return Array.from(text, foldCharacter).join('').replace(/\s+/g, ' ').trim();
}
// Folded text plus, for each folded character, the index of its source character.
function foldWithMap(text) {
  let folded = '';
  const map = [];
  for (let index = 0; index < text.length; index++) {
    const piece = foldCharacter(text[index]);
    folded += piece;
    for (let n = 0; n < piece.length; n++) map.push(index);
  }
  return {folded, map};
}

const groups = [...list.querySelectorAll('.subfield')].map(element => {
  const name = element.querySelector('.subfield-name').textContent;
  const notes = [...element.querySelectorAll('.topic-note')].map(note => ({
    note, terms: fold(name + ' ' + note.textContent)
  }));
  const entries = [...element.querySelectorAll('li > a')].map(link => {
    const titleElement = link.querySelector('.entry-title');
    const title = titleElement.textContent;
    const {folded, map} = foldWithMap(title);
    return {link, item: link.parentElement, titleElement, title, folded, map, terms: folded + ' ' + fold(name), marked: false};
  });
  return {element, name, entries, notes, count: element.querySelector('.item-count'), wasOpen: element.open, shown: entries.length};
});
const total = groups.reduce((sum, group) => sum + group.entries.length, 0);
const plural = (count, word) => `${count} ${word}${count === 1 ? '' : 's'}`;

function highlight(entry, words) {
  const ranges = [];
  for (const word of words) {
    for (let at = entry.folded.indexOf(word); at !== -1; at = entry.folded.indexOf(word, at + word.length)) {
      ranges.push([entry.map[at], entry.map[at + word.length - 1] + 1]);
    }
  }
  if (!ranges.length) {
    if (entry.marked) entry.titleElement.textContent = entry.title;
    entry.marked = false;
    return;
  }
  ranges.sort((a, b) => a[0] - b[0]);
  const merged = [ranges[0]];
  for (const range of ranges.slice(1)) {
    const last = merged[merged.length - 1];
    if (range[0] <= last[1]) last[1] = Math.max(last[1], range[1]);
    else merged.push(range);
  }
  const pieces = [];
  let cursor = 0;
  for (const [start, end] of merged) {
    pieces.push(entry.title.slice(cursor, start));
    const mark = document.createElement('mark');
    mark.textContent = entry.title.slice(start, end);
    pieces.push(mark);
    cursor = end;
  }
  pieces.push(entry.title.slice(cursor));
  entry.titleElement.replaceChildren(...pieces);
  entry.marked = true;
}

function visibleGroups() {
  return groups.filter(group => !group.element.hidden);
}
function updateToggleLabel() {
  toggleAll.textContent = visibleGroups().some(group => group.element.open) ? 'Collapse all' : 'Expand all';
}
function syncAddress() {
  const address = new URL(location.href);
  const query = input.value.trim();
  if (query) address.searchParams.set('q', query);
  else address.searchParams.delete('q');
  if (activeFilters.size) address.searchParams.set('show', [...activeFilters].join(','));
  else address.searchParams.delete('show');
  try { history.replaceState(null, '', address.href); } catch { /* file: previews */ }
}

function apply() {
  const words = fold(input.value).split(' ').filter(Boolean);
  const nowSearching = words.length > 0;
  const revealMatches = nowSearching || activeFilters.has('erdos');
  if (revealMatches && !revealingMatches) for (const group of groups) group.wasOpen = group.element.open;
  let shown = 0;
  let noteCount = 0;
  for (const group of groups) {
    group.shown = 0;
    let last;
    for (const entry of group.entries) {
      const visible = words.every(word => entry.terms.includes(word))
        && [...activeFilters].every(key => entry.item.hasAttribute('data-' + key));
      entry.item.hidden = !visible;
      highlight(entry, visible ? words : []);
      entry.item.removeAttribute('data-last');
      if (visible) {
        group.shown++;
        last = entry;
      }
    }
    // The tree line ends at the last file still showing.
    last?.item.setAttribute('data-last', '');
    let visibleNotes = 0;
    for (const {note, terms} of group.notes) {
      note.hidden = activeFilters.size > 0 || !words.every(word => terms.includes(word));
      if (!note.hidden) visibleNotes++;
    }
    noteCount += visibleNotes;
    group.element.hidden = group.shown + visibleNotes === 0;
    const counts = [];
    if (group.shown) counts.push(group.shown);
    if (visibleNotes) counts.push(plural(visibleNotes, 'note'));
    group.count.textContent = '(' + counts.join(' + ') + ')';
    if (revealMatches) group.element.open = !group.element.hidden;
    else if (revealingMatches) group.element.open = group.wasOpen;
    shown += group.shown;
  }
  revealingMatches = revealMatches;
  // Keep the two columns of folders even as folders drop out of the list.
  const showing = visibleGroups();
  const half = Math.ceil(showing.length / 2);
  columns[0].append(...showing.slice(0, half).map(group => group.element));
  columns[1].append(...showing.slice(half).map(group => group.element));
  const narrowed = nowSearching || activeFilters.size > 0;
  empty.hidden = shown + noteCount > 0;
  list.hidden = shown + noteCount === 0;
  const grouping = plural(visibleGroups().length, list.dataset.groupLabel || 'subfield');
  status.textContent = !shown ? (noteCount ? plural(noteCount, 'research note') : 'No matching titles')
    : narrowed ? `${plural(shown, 'matching title')} of ${total} in ${grouping}`
    : `${plural(total, 'title')} in ${grouping}`;
  if (shown && noteCount) status.textContent += ' · ' + plural(noteCount, 'research note');
  for (const button of filterButtons) button.setAttribute('aria-pressed', String(activeFilters.has(button.dataset.filter)));
  updateToggleLabel();
  syncAddress();
}

function reset() {
  input.value = '';
  activeFilters.clear();
  apply();
}
function focusable() {
  return [...list.querySelectorAll('.subfield:not([hidden]) > summary, .subfield[open]:not([hidden]) li:not([hidden]) > a, .subfield[open]:not([hidden]) .topic-note:not([hidden]) > summary')];
}

input.addEventListener('input', apply);
input.addEventListener('keydown', event => {
  if (event.key === 'Escape' && input.value) {
    event.preventDefault();
    input.value = '';
    apply();
  }
  if (event.key === 'ArrowDown') {
    event.preventDefault();
    focusable()[0]?.focus();
  }
});
// Enter opens the first match, as in the archive's own title search.
form.addEventListener('submit', event => {
  event.preventDefault();
  if (input.value.trim()) {
    const match = list.querySelector('.subfield:not([hidden]) li:not([hidden]) > a')
      || list.querySelector('.subfield:not([hidden]) .topic-note:not([hidden]) > summary');
    match?.click();
  }
});
for (const button of filterButtons) button.addEventListener('click', () => {
  const key = button.dataset.filter;
  if (activeFilters.has(key)) activeFilters.delete(key);
  else activeFilters.add(key);
  apply();
});
$('#directory-reset').addEventListener('click', () => { reset(); input.focus(); });
toggleAll.addEventListener('click', () => {
  const open = !visibleGroups().some(group => group.element.open);
  for (const group of visibleGroups()) group.element.open = open;
  updateToggleLabel();
});
for (const group of groups) group.element.addEventListener('toggle', updateToggleLabel);
list.addEventListener('keydown', event => {
  const direction = {ArrowDown: 1, ArrowUp: -1}[event.key];
  if (!direction) return;
  const items = focusable();
  const index = items.indexOf(event.target);
  if (index < 0) return;
  event.preventDefault();
  (items[index + direction] ?? (direction < 0 ? input : items[0])).focus();
});
document.addEventListener('keydown', event => {
  if (event.key !== '/' || event.metaKey || event.ctrlKey || event.altKey) return;
  if (event.target.closest('input, select, textarea')) return;
  event.preventDefault();
  input.focus();
  input.select();
});

// Restore a search from the address, so a shared or revisited link shows the same list.
const parameters = new URLSearchParams(location.search);
input.value = parameters.get('q') ?? '';
for (const key of (parameters.get('show') ?? '').split(',')) {
  if (filterButtons.some(button => button.dataset.filter === key)) activeFilters.add(key);
}
tools.hidden = false;
apply();
function revealNote() {
  const note = document.getElementById(location.hash.slice(1));
  if (!note?.matches('.topic-note') || note.hidden) return;
  note.closest('.subfield').open = true;
  note.open = true;
  note.scrollIntoView({block: 'start'});
}
window.addEventListener('hashchange', revealNote);
revealNote();
// Browsers may refill the search box when the visitor returns from a proof.
window.addEventListener('pageshow', apply);
}
