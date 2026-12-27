const $ = selector => document.querySelector(selector);
const menu = $('.select-menu');
const choices = [...menu.querySelectorAll('a')];
const choiceById = new Map();
for (const link of choices) {
  const id = link.getAttribute('href').replace(/^#/, '');
  link.dataset.proofId = id;
  link.href = `/mathematics/${id}`;
  choiceById.set(id, link);
}
const defaultChoice = menu.querySelector('a[data-default-proof]') ?? choices[0];
const reader = $('#reader');
const pages = $('#pages');
const zoomPreset = $('#zoom-preset');
const zoomOptions = $('#zoom-options');
const zoomSlider = $('#zoom-slider');
const readerTools = $('.reader-tools');
const readerFiles = $('.reader-files');
const searchForm = $('#manuscript-search');
const searchInput = $('#manuscript-query');
const searchResults = $('#manuscript-results');
const searchStatus = $('#manuscript-status');
const searchMatches = $('#manuscript-matches');
const message = $('#reader-message');
const previous = $('#prev');
const next = $('#next');
const picker = $('#record-picker');
const subjectGroups = [...menu.querySelectorAll(':scope > details')];
const folders = {};
const activeFilters = new Set();
for (const [key, title] of [['manuscripts', 'Manuscripts'], ['progress', 'In progress']]) {
  const folder = document.createElement('details');
  folder.className = 'folder-group';
  folder.dataset.folder = key;
  const heading = document.createElement('summary');
  heading.className = 'folder-heading';
  heading.innerHTML = `<span aria-hidden="true" class="pixel ${key === 'manuscripts' ? 'folder-icon' : 'work-icon'}"></span><span>${title}</span><span class="item-count"></span>`;
  folder.append(heading);
  folders[key] = folder;
}
for (const original of subjectGroups) {
  const links = [...original.querySelectorAll(':scope > a')];
  for (const [key, folder] of Object.entries(folders)) {
    const matching = links.filter(link => Boolean(link.querySelector('.record-status')) === (key === 'progress'));
    if (!matching.length) continue;
    const subject = document.createElement('details');
    subject.className = 'subject-group';
    subject.append(original.querySelector('summary').cloneNode(true));
    subject.querySelector('.pixel')?.remove();
    subject.querySelector('summary').append(Object.assign(document.createElement('span'), {className: 'item-count'}));
    subject.append(...matching);
    folder.append(subject);
  }
}
const indexFilters = {
  priority: link => Boolean(link.querySelector('.priority-badge')),
  novel: link => Boolean(link.querySelector('.novelty-star')),
  erdos: link => document.getElementById(link.dataset.proofId).dataset.topic === 'erdos',
  luminal: link => document.getElementById(link.dataset.proofId).dataset.partnership === 'luminal',
  lean: link => [
    'All stated results checked',
    'Main theorem checked',
    'Exact theorem checked by Lean native replay',
    'Exact infinite result checked by Lean native replay',
  ].includes(document.getElementById(link.dataset.proofId).dataset.leanStatus),
};
const compactFilters = $('.compact-index .index-filters');
for (const button of compactFilters.querySelectorAll('.index-filter')) {
  const key = button.dataset.filter;
  const count = choices.filter(indexFilters[key]).length;
  button.append(` (${count})`);
}
const desktopFilters = compactFilters.cloneNode(true);
menu.replaceChildren(desktopFilters, folders.manuscripts, folders.progress);
function updateIndexCounts() {
  for (const folder of Object.values(folders)) {
    let total = 0;
    for (const subject of folder.querySelectorAll('.subject-group')) {
      const count = [...subject.querySelectorAll(':scope > a')].filter(link => !link.hidden).length;
      subject.hidden = count === 0;
      subject.querySelector('.item-count').textContent = `(${count})`;
      total += count;
    }
    folder.querySelector(':scope > summary .item-count').textContent = `(${total})`;
  }
}
function setIndexFilter(filter) {
  if (filter === null) activeFilters.clear();
  else if (activeFilters.has(filter)) activeFilters.delete(filter);
  else activeFilters.add(filter);
  for (const link of choices) {
    link.hidden = [...activeFilters].some(key => !indexFilters[key](link));
  }
  for (const button of document.querySelectorAll('.index-filter')) {
    button.setAttribute('aria-pressed', String(activeFilters.has(button.dataset.filter)));
  }
  updateIndexCounts();
  folders.progress.hidden = !folders.progress.querySelector('a:not([hidden])');
  rebuildPicker();
}
updateIndexCounts();
for (const button of document.querySelectorAll('.index-filter')) button.addEventListener('click', () => {
  setIndexFilter(button.dataset.filter);
  const selected = menu.querySelector('a[aria-current]') ?? defaultChoice;
  const firstMatch = choices.find(link => !link.hidden);
  if (selected.hidden && firstMatch) navigateToProof(firstMatch.dataset.proofId);
});
let record, loader, pdf, pageNumber = 1, generation = 0, drawing = 0, resizeTimer, frameWidth = 0, frameHeight = 0;
const fitLabels = {'fit-page': 'Fit page', 'fit-width': 'Fit width'};
let zoomMode = 'fit-page', zoomTimer;
const pdfModule = () => import('/vendor/pdfjs-5.4.624/pdf.js');

function pageControls() {
  previous.disabled = !pdf || pageNumber === 1;
  next.disabled = !pdf || pageNumber >= pdf.numPages;
  $('#page-count').textContent = pdf ? `Page ${pageNumber} of ${pdf.numPages}` : 'Page —';
}
function visiblePage() {
  const frames = [...pages.querySelectorAll('.paper-page')];
  if (!frames.length) return;
  const readingEdge = pages.scrollTop + Math.min(40, pages.clientHeight / 4);
  let closest = frames[0];
  for (const frame of frames) {
    if (frame.offsetTop > readingEdge) break;
    closest = frame;
  }
  pageNumber = Number(closest.dataset.page);
  pageControls();
}
function normalizeTitle(text) {
  return text.normalize('NFKC').toLowerCase().replace(/\s+/g, ' ').trim();
}
const manuscriptTitles = choices.flatMap(link => {
  const id = link.dataset.proofId;
  const entry = document.getElementById(id);
  if (!entry.dataset.pdf) return [];
  const title = link.querySelector('.proof-title').firstChild.textContent.trim();
  return [{id, href: `/mathematics/${id}`, title, terms: normalizeTitle(title + ' ' + (entry.dataset.title || ''))}];
});
function showTitleMatches() {
  const query = normalizeTitle(searchInput.value);
  searchMatches.replaceChildren();
  searchResults.hidden = !query;
  if (!query) return;
  const words = query.split(' ');
  for (const manuscript of manuscriptTitles) {
    if (!words.every(word => manuscript.terms.includes(word))) continue;
    const result = document.createElement('li');
    const link = document.createElement('a');
    link.href = manuscript.href;
    link.dataset.proofId = manuscript.id;
    link.textContent = manuscript.title;
    result.append(link);
    searchMatches.append(result);
  }
  const count = searchMatches.children.length;
  searchStatus.textContent = count ? `${count} matching ${count === 1 ? 'title' : 'titles'}` : 'No matching titles';
}
searchInput.addEventListener('input', showTitleMatches);
searchInput.addEventListener('focus', showTitleMatches);
searchForm.addEventListener('submit', event => {
  event.preventDefault();
  if (!searchResults.hidden) searchMatches.querySelector('a')?.click();
});
searchMatches.addEventListener('click', event => {
  const link = event.target.closest('a');
  if (!link || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
  event.preventDefault();
  searchInput.value = '';
  searchResults.hidden = true;
  searchInput.blur();
  navigateToProof(link.dataset.proofId, {revealInIndex: true});
});
searchForm.addEventListener('keydown', event => {
  if (event.key === 'Escape' && !searchResults.hidden) {
    event.preventDefault();
    searchInput.focus();
    searchResults.hidden = true;
  }
});
for (const eventName of ['pointerdown', 'focusin']) {
  document.addEventListener(eventName, event => {
    if (!searchForm.contains(event.target)) searchResults.hidden = true;
  });
}
// PDF.js canvas and selectable text do not include interactive link annotations.
async function addPaperLinks(file, page, frame, viewport, frames, current) {
  const annotations = await page.getAnnotations({intent: 'display'});
  if (!current()) return;
  for (const item of annotations) {
    if (item.subtype !== 'Link' || !item.rect || item.noView || item.hidden) continue;
    const [x1, y1, x2, y2] = viewport.convertToViewportRectangle(item.rect);
    if (![x1,y1,x2,y2].every(Number.isFinite)) continue;
    const link = document.createElement('a');
    link.className = 'pdf-link';
    Object.assign(link.style, {
      position: 'absolute', zIndex: '3', left: Math.min(x1,x2) + 'px',
      top: Math.min(y1,y2) + 'px', width: Math.abs(x2-x1) + 'px',
      height: Math.abs(y2-y1) + 'px'
    });
    if (item.url && /^(https?:\/\/|mailto:)/i.test(item.url)) {
      link.href = item.url;
      link.target = '_blank';
      link.rel = 'noopener noreferrer';
      link.title = link.hostname === 'www.luminal.com' ? 'Luminal' : item.url;
    } else if (item.dest) {
      const named = typeof item.dest === 'string';
      const original = document.getElementById('original').href;
      link.href = original + (named ? '#nameddest=' + encodeURIComponent(item.dest) : '');
      link.title = named ? 'Go to ' + item.dest.replace(/[.]/g, ' ') : 'Go to reference';
      link.addEventListener('click', async event => {
        if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
        event.preventDefault();
        try {
          const dest = named ? await file.getDestination(item.dest) : item.dest;
          const index = Number.isInteger(dest[0]) ? dest[0] : await file.getPageIndex(dest[0]);
          if (!current()) return;
          const target = frames[index];
          if (!target) throw new Error('Missing destination');
          const type = dest[1]?.name;
          const y = type === 'XYZ' ? dest[3] : type === 'FitR' ? dest[5] :
            ['FitH','FitBH'].includes(type) ? dest[2] : null;
          const x = ['XYZ','FitR'].includes(type) ? dest[2] : null;
          const view = target.viewport;
          const [left, top] = view.convertToViewportPoint(x ?? view.viewBox[0], y ?? view.viewBox[3]);
          const el = target.frame;
          el.focus({preventScroll:true});
          pages.scrollTop = Math.max(0, el.offsetTop + top - 24);
          if (Number.isFinite(x) && (el.offsetLeft + left < pages.scrollLeft ||
              el.offsetLeft + left > pages.scrollLeft + pages.clientWidth - 40)) {
            pages.scrollLeft = Math.max(0, el.offsetLeft + left - 24);
          }
          visiblePage();
        } catch {
          if (current()) location.assign(link.href);
        }
      });
    } else continue;
    link.setAttribute('aria-label', link.title);
    frame.append(link);
  }
}

async function drawPages(resetScroll = false) {
  if (!pdf) return;
  const ticket = ++drawing;
  const frames = [];
  const oldFraction = pages.scrollTop / Math.max(1, pages.scrollHeight - pages.clientHeight);
  const file = pdf;
  const mode = zoomMode;
  const {TextLayer} = await pdfModule();
  if (ticket !== drawing) return;
  pages.replaceChildren();
  message.textContent = 'Rendering manuscript…';
  const padding = getComputedStyle(pages);
  const width = pages.clientWidth - parseFloat(padding.paddingLeft) - parseFloat(padding.paddingRight);
  const height = pages.clientHeight - parseFloat(padding.paddingTop) - parseFloat(padding.paddingBottom);
  try {
    for (let number = 1; number <= file.numPages; number++) {
      const page = await file.getPage(number);
      if (ticket !== drawing) return;
      const unscaled = page.getViewport({scale: 1});
      let scale = Number(mode) / 75;
      if (fitLabels[mode]) {
        scale = width / unscaled.width;
        if (mode === 'fit-page') scale = Math.min(scale, height / unscaled.height);
      }
      if (number === 1 && fitLabels[mode]) {
        zoomSlider.value = Math.max(20, Math.min(200, Math.round(scale * 75)));
      }
      const viewport = page.getViewport({scale});
      const frame = document.createElement('div');
      frame.className = 'paper-page';
      frame.dataset.page = number;
      frame.setAttribute('role', 'group');
      frame.setAttribute('aria-label', `Page ${number} of ${file.numPages}`);
      frame.style.width = viewport.width + 'px';
      frame.style.height = viewport.height + 'px';
      if (mode === 'fit-page') frame.style.marginBottom = Math.max(16, height - viewport.height + 16) + 'px';
      frame.style.setProperty('--total-scale-factor', scale);
      const canvas = document.createElement('canvas');
      canvas.setAttribute('aria-hidden', 'true');
      const density = Math.min(Math.max(2, devicePixelRatio || 1), 3);
      canvas.width = Math.ceil(viewport.width * density);
      canvas.height = Math.ceil(viewport.height * density);
      const layer = document.createElement('div');
      layer.className = 'textLayer';
      frame.tabIndex = -1;
      frames.push({frame, viewport, page});
      frame.append(canvas, layer);
      pages.append(frame);
      await page.render({canvasContext: canvas.getContext('2d'), viewport,
        transform: [density, 0, 0, density, 0, 0]}).promise;
      if (ticket !== drawing) return;
      await new TextLayer({textContentSource: page.streamTextContent(), container: layer, viewport}).render();
      if (ticket !== drawing) return;
    }
    const current = () => ticket === drawing && file === pdf;
    for (const {page, frame, viewport} of frames) {
      addPaperLinks(file, page, frame, viewport, frames, current).catch(error =>
        console.warn('Could not load manuscript links', error));
    }
    pages.scrollTop = resetScroll ? 0 : oldFraction * (pages.scrollHeight - pages.clientHeight);
    if (resetScroll) pages.scrollLeft = 0;
    message.textContent = '';
    visiblePage();
  } catch {
    if (ticket === drawing) useBrowserReader();
  }
}
function useBrowserReader() {
  drawing++;
  loader?.destroy();
  loader = pdf = undefined;
  pageControls();
  zoomPreset.disabled = zoomSlider.disabled = true;
  const frame = document.createElement('iframe');
  frame.title = 'Manuscript PDF';
  frame.src = $('#original').href;
  frame.style.cssText = 'display:block;width:100%;height:100%;border:0';
  pages.replaceChildren(frame);
  message.textContent = 'Using the browser PDF viewer. If it stays blank, choose Download PDF.';
}
async function openFile(url, retry = true) {
  zoomPreset.disabled = zoomSlider.disabled = false;
  const ticket = ++generation;
  drawing++;
  message.textContent = 'Opening manuscript…';
  loader?.destroy();
  loader = pdf = undefined;
  pages.replaceChildren();
  pageNumber = 1;
  pageControls();
  try {
    const {getDocument, GlobalWorkerOptions} = await pdfModule();
    if (ticket !== generation) return;
    GlobalWorkerOptions.workerSrc = '/vendor/pdfjs-5.4.624/pdf.worker.js';
    loader = getDocument({url, isEvalSupported: false});
    const loaded = await loader.promise;
    if (ticket !== generation) return;
    pdf = loaded;
    await drawPages(true);
  } catch {
    if (ticket !== generation) return;
    if (retry) {
      // Bypass a cached error response and retain the working URL for downloads.
      const fresh = new URL(url);
      fresh.searchParams.set('retry', Date.now());
      $('#original').href = fresh.href;
      return openFile(fresh.href, false);
    }
    useBrowserReader();
  }
}
function proofIdFromLocation() {
  const match = location.pathname.match(/^\/mathematics\/([^/]+)(?:\/(?:index\.html)?)?$/);
  if (match && match[1] !== 'daily-progress') {
    return decodeURIComponent(match[1]);
  }
  const rawHash = location.hash === '#in-progress' ? 'dissonant-canon' : location.hash.replace(/^#/, '');
  return rawHash || defaultChoice.dataset.proofId;
}
function updateRouteMetadata(id, title) {
  document.title = `${title} — Mathematics — Jacob Budnitz`;
  const canonical = document.querySelector('link[rel="canonical"]');
  if (canonical && canonical.href) {
    canonical.href = new URL(`/mathematics/${id}`, canonical.href).href;
  }
}
function navigateToProof(id, {replace = false, revealInIndex = false} = {}) {
  const targetPath = `/mathematics/${id}`;
  if (!choiceById.has(id)) {
    // An older shared archive may be missing a proof linked by its legacy hash.
    if (location.pathname === '/math-proof.html' && /^[a-z0-9-]+$/.test(id)) {
      location.replace(`${targetPath}/`);
    }
    return;
  }
  if (location.protocol !== 'file:' && (location.pathname !== targetPath || location.hash)) {
    history[replace ? 'replaceState' : 'pushState']({proofId: id}, '', targetPath);
  }
  selectProof(id, revealInIndex);
}
function selectProof(proofId = proofIdFromLocation(), revealInIndex = false) {
  const selected = choiceById.get(proofId);
  if (!selected) return;
  const selectedId = selected.dataset.proofId;
  if (selected.hidden) setIndexFilter(null);
  if (revealInIndex) {
    selected.closest('.subject-group').open = true;
    selected.closest('.folder-group').open = true;
  }
  const selectedRecord = document.getElementById(selectedId);
  if (selectedRecord === record) return;
  requestAnimationFrame(() => window.scrollTo({top: 0, behavior: 'instant'}));
  document.getElementById('luminal-credit').hidden = selectedRecord.dataset.partnership !== 'luminal';
  record = selectedRecord;
  picker.value = selectedId;
  for (const choice of choices) {
    const active = choice === selected;
    document.getElementById(choice.dataset.proofId).hidden = !active;
    if (active) choice.setAttribute('aria-current', 'location');
    else choice.removeAttribute('aria-current');
  }
  const displayTitle = record.dataset.title || record.querySelector('h2').textContent;
  $('#file-status').hidden = false;
  $('#file-status').textContent = displayTitle;
  updateRouteMetadata(selectedId, displayTitle);
  $('#activation').hidden = selectedId !== 'proof-4';
  $('#endpoint-visual').hidden = selectedId !== 'proof-3';
  for (const visual of document.querySelectorAll('.proof-visual')) {
    visual.hidden = visual.dataset.proof !== record.id;
    if (visual.id === 'dyck-transpositions-visual') {
      const image = visual.querySelector('img');
      const button = visual.querySelector('button');
      if (image && button) {
        const still = '/images/proof-visuals/dyck-transpositions.png?v=bootstrap';
        const animation = visual.querySelector('a').href;
        const show = playing => {
          image.src = playing ? animation : still;
          button.textContent = playing ? 'Stop' : 'Play';
        };
        button.onclick = () => show(image.src !== animation);
        show(!visual.hidden && !matchMedia('(prefers-reduced-motion: reduce)').matches);
      }
    }
  }
  round = 0;
  if (!$('#activation').hidden) drawGrid();
  const baseOrigin = location.protocol === 'file:' ? location.href : location.origin + '/';
  const source = $('#word-source');
  source.hidden = !record.dataset.source;
  if (record.dataset.source) source.href = new URL(record.dataset.source, baseOrigin).href;
  else source.removeAttribute('href');
  const supplement = $('#lean-supplement');
  supplement.hidden = !record.dataset.leanDownload;
  if (record.dataset.leanDownload) {
    supplement.href = new URL(record.dataset.leanDownload, baseOrigin).href;
  } else {
    supplement.removeAttribute('href');
  }
  const paper = record.dataset.pdf;
  readerFiles.hidden = !paper;
  $('.files').hidden = Boolean(paper);
  reader.hidden = !paper;
  $('#original').hidden = !paper;
  if (paper && readerFiles.parentElement !== readerTools) readerTools.append(readerFiles);
  if (!paper) reader.before(readerFiles);
  if (paper) {
    const versionedPaper = new URL(paper, baseOrigin);
    versionedPaper.searchParams.set('v', 'reading-20261227');
    $('#original').href = versionedPaper.href;
    openFile(versionedPaper.href);
  } else {
    generation++;
    drawing++;
    loader?.destroy();
    loader = pdf = undefined;
    pages.replaceChildren();
    pageControls();
  }
}
function turnPage(offset) {
  const target = pageNumber + offset;
  if (!pdf || target < 1 || target > pdf.numPages) return;
  const frame = pages.querySelector(`[data-page="${target}"]`);
  if (frame) pages.scrollTo({top: frame.offsetTop - parseFloat(getComputedStyle(pages).paddingTop), behavior: 'smooth'});
}
previous.addEventListener('click', () => turnPage(-1));
next.addEventListener('click', () => turnPage(1));
pages.addEventListener('scroll', visiblePage, {passive: true});
pages.addEventListener('keydown', event => {
  if (event.key !== 'ArrowRight' && event.key !== 'ArrowLeft') return;
  event.preventDefault();
  turnPage(event.key === 'ArrowRight' ? 1 : -1);
});
function closeZoomOptions() {
  zoomOptions.hidden = true;
  zoomPreset.setAttribute('aria-expanded', 'false');
}
function setZoom(value, render = true) {
  zoomMode = value;
  const label = fitLabels[value] ?? `${value}%`;
  $('#zoom-preset-value').textContent = label;
  if (!fitLabels[value]) {
    zoomSlider.value = value;
  }
  zoomOptions.querySelectorAll('[data-zoom]').forEach(option => {
    option.setAttribute('aria-selected', String(option.dataset.zoom === value));
  });
  if (render) drawPages();
}
zoomPreset.addEventListener('click', () => {
  const opening = zoomOptions.hidden;
  zoomOptions.hidden = !opening;
  zoomPreset.setAttribute('aria-expanded', String(opening));
  if (opening) (zoomOptions.querySelector('[aria-selected="true"]') ?? zoomOptions.firstElementChild).focus();
});
zoomOptions.addEventListener('click', event => {
  const option = event.target.closest('[data-zoom]');
  if (!option) return;
  setZoom(option.dataset.zoom);
  closeZoomOptions();
  zoomPreset.focus();
});
zoomOptions.addEventListener('keydown', event => {
  const options = [...zoomOptions.querySelectorAll('[data-zoom]')];
  const index = options.indexOf(document.activeElement);
  if (event.key === 'Escape') { closeZoomOptions(); zoomPreset.focus(); return; }
  if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
    event.preventDefault();
    options[(index + (event.key === 'ArrowDown' ? 1 : -1) + options.length) % options.length].focus();
  }
});
document.addEventListener('click', event => {
  if (!event.target.closest('.xp-combo')) closeZoomOptions();
});
zoomSlider.addEventListener('input', () => {
  setZoom(zoomSlider.value, false);
  clearTimeout(zoomTimer);
  zoomTimer = setTimeout(() => drawPages(), 140);
});
zoomSlider.addEventListener('change', () => {
  clearTimeout(zoomTimer);
  drawPages();
});
new ResizeObserver(() => {
  const width = pages.clientWidth;
  const height = pages.clientHeight;
  if (reader.hidden || !fitLabels[zoomMode] || (width === frameWidth && height === frameHeight)) return;
  frameWidth = width;
  frameHeight = height;
  clearTimeout(resizeTimer);
  resizeTimer = setTimeout(() => drawPages(), 100);
}).observe(pages);
menu.addEventListener('keydown', event => {
  const direction = {ArrowDown: 1, ArrowUp: -1}[event.key];
  if (!direction) return;
  const visible = [...menu.querySelectorAll('.folder-group > summary, .folder-group[open] .subject-group:not([hidden]) > summary, .folder-group[open] .subject-group[open] > a:not([hidden])')];
  const index = visible.indexOf(event.target);
  if (index < 0) return;
  event.preventDefault();
  visible[(index + direction + visible.length) % visible.length].focus();
});
function rebuildPicker() {
  picker.replaceChildren();
  for (const subfield of menu.querySelectorAll('.subject-group:not([hidden])')) {
    const group = document.createElement('optgroup');
    group.label = subfield.querySelector('.subfield-name').textContent;
    for (const link of subfield.querySelectorAll('a:not([hidden])')) {
      const title = link.querySelector('.proof-title').firstChild.textContent;
      const badges = [...link.querySelectorAll('.proof-title [role="img"]')].map(badge => badge.textContent);
      const status = link.querySelector('.record-status')?.textContent;
      const label = [title, ...badges].join(' ');
      group.append(new Option(status ? `${label} (${status})` : label, link.dataset.proofId));
    }
    picker.append(group);
  }
  const selected = menu.querySelector('a[aria-current]:not([hidden])');
  if (selected) picker.value = selected.dataset.proofId;
}
rebuildPicker();
$('.compact-index').hidden = false;
const compactLayout = matchMedia('(max-width: 720px)');
function placeManuscriptSearch() {
  searchResults.hidden = true;
  if (compactLayout.matches) picker.before(searchForm);
  else $('#original').before(searchForm);
}
compactLayout.addEventListener('change', placeManuscriptSearch);
placeManuscriptSearch();
picker.addEventListener('change', () => { navigateToProof(picker.value, {revealInIndex: true}); });
const times = ['3010103', '212x212', '10x0x01', '0x010x0', '10x0x01', '212x212', '3010103'];
let round = 0;
function drawGrid() {
  const grid = $('#grid');
  const ctx = grid.getContext('2d');
  let active = 0;
  times.forEach((row, y) => [...row].forEach((cell, x) => {
    const live = cell !== 'x' && Number(cell) <= round;
    if (live) active++;
    ctx.fillStyle = cell === 'x' ? '#55586b' : !live ? '#f3f5f7' : cell === '0' ? '#2155a5' : '#4b9144';
    ctx.fillRect(14*x,14*y,13,13);
    if (cell === 'x') {
      ctx.fillStyle = '#d8d8d1';
      for (let i=0; i<5; i++) {
        ctx.fillRect(14*x+4+i,14*y+4+i,1,1);
        ctx.fillRect(14*x+8-i,14*y+4+i,1,1);
      }
    }
  }));
  $('#round').textContent = 'Round ' + round + ' · ' + active + '/41 active';
  grid.setAttribute('aria-label', $('#round').textContent + ', eight blocked sites');
  $('#step').textContent = round === 3 ? 'Reset grid' : 'Next round';
}
$('#step').addEventListener('click', () => { round = (round + 1) % 4; drawGrid(); });
const endpointVisual = $('#endpoint-visual');
function updateEndpoints() {
  const left = endpointVisual.querySelector('[data-end="left"][aria-pressed="true"]').dataset.choice;
  const right = endpointVisual.querySelector('[data-end="right"][aria-pressed="true"]').dataset.choice;
  endpointVisual.querySelectorAll('[data-vertex]').forEach(vertex => {
    vertex.classList.toggle('selected', vertex.dataset.vertex === left || vertex.dataset.vertex === right);
  });
  const choice = (left === 'a' ? 0 : 2) + (right === 'f' ? 1 : 2);
  $('#endpoint-result').textContent = `Selected set: {${left}, ${right}} · choice ${choice} of 4`;
}
endpointVisual.addEventListener('click', event => {
  const button = event.target.closest('button[data-end]');
  if (!button) return;
  endpointVisual.querySelectorAll(`[data-end="${button.dataset.end}"]`).forEach(option => {
    option.setAttribute('aria-pressed', String(option === button));
  });
  updateEndpoints();
});
updateEndpoints();
const visualDialog = $('#visual-dialog');
const visualBody = $('#visual-dialog-body');
let visualHome;
function enlargeVisual(id) {
  const visual = $('#' + id);
  if (!visual || visualDialog.open) return;
  visualHome = {visual, parent: visual.parentNode, next: visual.nextSibling};
  $('#visual-dialog-title').textContent = id === 'activation' ? 'Activation grid' : visual.querySelector('h3').textContent;
  visualBody.append(visual);
  visualDialog.showModal();
  $('#visual-close').focus();
}
document.querySelectorAll('.visual-expand').forEach(button => {
  button.addEventListener('click', () => setTimeout(() => enlargeVisual(button.dataset.visual), 0));
});
for (const [selector, id] of [['#grid', 'activation'], ['.hyperpath-edges', 'endpoint-visual']]) {
  const target = $(selector);
  target.addEventListener('click', () => setTimeout(() => enlargeVisual(id), 0));
  target.addEventListener('keydown', event => {
    if (event.key !== 'Enter' && event.key !== ' ') return;
    event.preventDefault();
    setTimeout(() => enlargeVisual(id), 0);
  });
}
$('#visual-close').addEventListener('click', () => visualDialog.close());
visualDialog.addEventListener('click', event => {
  if (event.target === visualDialog) visualDialog.close();
});
visualDialog.addEventListener('close', () => {
  if (!visualHome) return;
  visualHome.parent.insertBefore(visualHome.visual, visualHome.next);
  const expand = visualHome.visual.querySelector('.visual-expand');
  visualHome = undefined;
  expand?.focus();
});
menu.addEventListener('click', event => {
  const link = event.target.closest('a[data-proof-id]');
  if (!link || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
  event.preventDefault();
  navigateToProof(link.dataset.proofId);
});
document.addEventListener('click', event => {
  const link = event.target.closest('a[href^="#"]');
  if (!link || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
  const id = link.getAttribute('href').slice(1);
  if (!choiceById.has(id)) return;
  event.preventDefault();
  navigateToProof(id, {revealInIndex: true});
});
window.addEventListener('popstate', () => selectProof(proofIdFromLocation(), true));
window.addEventListener('hashchange', () => navigateToProof(proofIdFromLocation(), {replace: true, revealInIndex: true}));
if (matchMedia('(min-width: 1500px)').matches) setZoom('118', false);
navigateToProof(proofIdFromLocation(), {replace: true, revealInIndex: true});
