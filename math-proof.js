const $ = selector => document.querySelector(selector);
const menu = $('.select-menu');
const choices = [...menu.querySelectorAll('a')];
const reader = $('#reader');
const pages = $('#pages');
const zoom = $('#zoom');
const message = $('#reader-message');
const previous = $('#prev');
const next = $('#next');
const picker = $('#record-picker');
let record, loader, pdf, pageNumber = 1, generation = 0, drawing = 0, resizeTimer, frameWidth = 0;
const pdfModule = () => import('./vendor/pdfjs-5.4.624/pdf.js');

function pageControls() {
  previous.disabled = !pdf || pageNumber === 1;
  next.disabled = !pdf || pageNumber >= pdf.numPages;
  $('#page-count').textContent = pdf ? `Page ${pageNumber} of ${pdf.numPages}` : 'Page —';
}
function visiblePage() {
  const frames = [...pages.querySelectorAll('.paper-page')];
  if (!frames.length) return;
  const center = pages.scrollTop + pages.clientHeight / 2;
  let closest = frames[0], distance = Infinity;
  for (const frame of frames) {
    const gap = Math.abs(frame.offsetTop + frame.offsetHeight / 2 - center);
    if (gap < distance) { closest = frame; distance = gap; }
  }
  pageNumber = Number(closest.dataset.page);
  pageControls();
}
async function drawPages(resetScroll = false) {
  if (!pdf) return;
  const ticket = ++drawing;
  const oldFraction = pages.scrollTop / Math.max(1, pages.scrollHeight - pages.clientHeight);
  const file = pdf;
  const {TextLayer} = await pdfModule();
  const frames = [];
  pages.replaceChildren();
  message.textContent = 'Rendering manuscript…';
  try {
    for (let number = 1; number <= file.numPages; number++) {
      const page = await file.getPage(number);
      if (ticket !== drawing) return;
      const width = pages.clientWidth - 2 * parseFloat(getComputedStyle(pages).paddingLeft);
      const scale = zoom.value === 'fit' ? width / page.getViewport({scale: 1}).width : Number(zoom.value) * 96 / 72;
      const viewport = page.getViewport({scale});
      const frame = document.createElement('div');
      frame.className = 'paper-page';
      frame.dataset.page = number;
      frame.setAttribute('role', 'group');
      frame.setAttribute('aria-label', `Page ${number} of ${file.numPages}`);
      frame.style.width = viewport.width + 'px';
      frame.style.height = viewport.height + 'px';
      frame.style.setProperty('--total-scale-factor', scale);
      const canvas = document.createElement('canvas');
      canvas.setAttribute('aria-hidden', 'true');
      const density = Math.min(Math.max(2, devicePixelRatio || 1), 3);
      canvas.width = Math.ceil(viewport.width * density);
      canvas.height = Math.ceil(viewport.height * density);
      const layer = document.createElement('div');
      layer.className = 'textLayer';
      frame.append(canvas, layer);
      pages.append(frame);
      frames.push(frame);
      await page.render({canvasContext: canvas.getContext('2d'), viewport,
        transform: [density, 0, 0, density, 0, 0]}).promise;
      if (ticket !== drawing) return;
      await new TextLayer({textContentSource: page.streamTextContent(), container: layer, viewport}).render();
      if (ticket !== drawing) return;
    }
    pages.scrollTop = resetScroll ? 0 : oldFraction * (pages.scrollHeight - pages.clientHeight);
    if (resetScroll) pages.scrollLeft = 0;
    message.textContent = '';
    visiblePage();
  } catch {
    if (ticket === drawing) message.textContent = 'This manuscript could not be displayed. Download the PDF to read it.';
  }
}
async function openFile(url) {
  const ticket = ++generation;
  message.textContent = 'Opening manuscript…';
  loader?.destroy();
  loader = pdf = undefined;
  pages.replaceChildren();
  pageNumber = 1;
  pageControls();
  try {
    const {getDocument, GlobalWorkerOptions} = await pdfModule();
    if (ticket !== generation) return;
    GlobalWorkerOptions.workerSrc = './vendor/pdfjs-5.4.624/pdf.worker.js';
    loader = getDocument({url, isEvalSupported: false});
    const loaded = await loader.promise;
    if (ticket !== generation) return;
    pdf = loaded;
    await drawPages(true);
  } catch {
    if (ticket === generation) message.textContent = 'This manuscript could not be displayed. Download the PDF to read it.';
  }
}
function selectProof() {
  const hash = location.hash === '#in-progress' ? '#dissonant-canon' : location.hash;
  const selected = choices.find(link => link.hash === hash) ?? choices[0];
  const selectedRecord = $(selected.hash);
  if (selectedRecord === record) return;
  requestAnimationFrame(() => window.scrollTo({top: 0, behavior: 'instant'}));
  record = selectedRecord;
  picker.value = selected.hash;
  for (const choice of choices) {
    const active = choice === selected;
    $(choice.hash).hidden = !active;
    if (active) choice.setAttribute('aria-current', 'location');
    else choice.removeAttribute('aria-current');
  }
  $('#file-status').hidden = false;
  $('#file-status').textContent = record.dataset.title || record.querySelector('h2').textContent;
  $('#activation').hidden = selected.hash !== '#proof-4';
  $('#endpoint-visual').hidden = selected.hash !== '#proof-3';
  round = 0;
  if (!$('#activation').hidden) drawGrid();
  const paper = record.dataset.pdf;
  $('.files').hidden = Boolean(paper);
  reader.hidden = !paper;
  if (paper) {
    $('#original').href = paper;
    openFile(paper);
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
  pages.querySelector(`[data-page="${target}"]`)?.scrollIntoView({block: 'start', behavior: 'smooth'});
}
previous.addEventListener('click', () => turnPage(-1));
next.addEventListener('click', () => turnPage(1));
pages.addEventListener('scroll', visiblePage, {passive: true});
pages.addEventListener('keydown', event => {
  if (event.key !== 'ArrowRight' && event.key !== 'ArrowLeft') return;
  event.preventDefault();
  turnPage(event.key === 'ArrowRight' ? 1 : -1);
});
zoom.addEventListener('change', () => drawPages());
new ResizeObserver(() => {
  const width = pages.clientWidth;
  if (reader.hidden || zoom.value !== 'fit' || width === frameWidth) return;
  frameWidth = width;
  clearTimeout(resizeTimer);
  resizeTimer = setTimeout(() => drawPages(), 100);
}).observe(pages);
menu.addEventListener('keydown', event => {
  const direction = {ArrowDown: 1, ArrowUp: -1}[event.key];
  const index = choices.indexOf(event.target);
  if (!direction || index < 0) return;
  event.preventDefault();
  choices[(index + direction + choices.length) % choices.length].focus();
});
let group;
for (const item of menu.children) {
  if (item.matches('h2')) {
    group = document.createElement('optgroup');
    group.label = item.textContent;
    picker.append(group);
  } else group.append(new Option(item.textContent, item.hash));
}
$('.compact-index').hidden = false;
picker.addEventListener('change', () => { location.hash = picker.value; });
const expand = $('#expand');
expand.hidden = false;
expand.addEventListener('click', () => {
  const large = $('.desktop').classList.toggle('maximized');
  expand.setAttribute('aria-pressed', String(large));
  expand.title = large ? 'Restore workspace size' : 'Maximize workspace';
  expand.setAttribute('aria-label', expand.title);
});
const times = ['3210123','210x012','10x0x01','0x010x0','56x0x21','430x210','0210101'];
let round = 0;
function drawGrid() {
  const grid = $('#grid');
  const ctx = grid.getContext('2d');
  let active = 0;
  times.forEach((row, y) => [...row].forEach((cell, x) => {
    const live = cell !== 'x' && Number(cell) <= round;
    if (live) active++;
    ctx.fillStyle = cell === 'x' ? '#55586b' : !live ? '#fffcf2' : cell === '0' ? '#2155a5' : '#4b9144';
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
  $('#step').textContent = round === 6 ? 'Reset grid' : 'Next round';
}
$('#step').addEventListener('click', () => { round = (round + 1) % 7; drawGrid(); });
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
window.addEventListener('hashchange', selectProof);
selectProof();
