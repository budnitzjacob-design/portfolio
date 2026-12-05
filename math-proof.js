const $ = selector => document.querySelector(selector);
const menu = $('.select-menu');
const choices = [...menu.querySelectorAll('a')];
const reader = $('#reader');
const pages = $('#pages');
const zoom = $('#zoom');
const message = $('#reader-message');
const previous = $('#prev');
const next = $('#next');
const paperButton = $('#show-paper');
const notesButton = $('#show-notes');
let record, paper, loader, pdf;
let pageNumber = 1;
let generation = 0;
let opening = false;
let drawing = 0;
let frameWidth = 0;
let resizeTimer;

const pdfModule = () => import('./vendor/pdfjs-5.4.624/pdf.js');

function pageControls() {
  previous.disabled = !pdf || pageNumber === 1;
  next.disabled = !pdf || pageNumber >= pdf.numPages;
  $('#page-count').textContent = pdf ? 'Page ' + pageNumber + ' of ' + pdf.numPages : 'Page —';
}

async function drawPage(resetScroll = false) {
  if (reader.hidden || !pdf) return;
  const ticket = ++drawing;
  const file = pdf;
  const number = pageNumber;
  const before = pages.scrollTop / Math.max(1, pages.scrollHeight);
  pageControls();
  try {
    const {TextLayer} = await pdfModule();
    const page = await file.getPage(number);
    if (ticket !== drawing) return;
    const width = pages.clientWidth - 2 * parseFloat(getComputedStyle(pages).paddingLeft);
    const scale = zoom.value === 'fit' ? width / page.getViewport({scale: 1}).width : Number(zoom.value) * 96 / 72;
    const viewport = page.getViewport({scale});
    const frame = document.createElement('div');
    frame.className = 'paper-page';
    frame.setAttribute('role', 'group');
    frame.setAttribute('aria-label', 'Page ' + number);
    frame.style.width = viewport.width + 'px';
    frame.style.height = viewport.height + 'px';
    frame.style.setProperty('--total-scale-factor', scale);
    const canvas = document.createElement('canvas');
    canvas.setAttribute('aria-hidden', 'true');
    const density = Math.min(Math.max(2, window.devicePixelRatio || 1), 3);
    canvas.width = Math.ceil(viewport.width * density);
    canvas.height = Math.ceil(viewport.height * density);
    const layer = document.createElement('div');
    layer.className = 'textLayer';
    frame.append(canvas, layer);
    await page.render({canvasContext: canvas.getContext('2d'), viewport,
      transform: [density, 0, 0, density, 0, 0]}).promise;
    if (ticket !== drawing) return;
    await new TextLayer({textContentSource: page.streamTextContent(), container: layer, viewport}).render();
    if (ticket !== drawing) return;
    pages.replaceChildren(frame);
    pages.scrollTop = resetScroll ? 0 : before * pages.scrollHeight;
    if (resetScroll) pages.scrollLeft = 0;
    message.textContent = '';
  } catch {
    if (ticket === drawing) message.textContent = 'This page could not be displayed. Download the PDF to read it.';
  }
}

async function openFile() {
  const ticket = generation;
  opening = true;
  message.textContent = 'Opening manuscript…';
  try {
    const {getDocument, GlobalWorkerOptions} = await pdfModule();
    if (ticket !== generation) return;
    GlobalWorkerOptions.workerSrc = './vendor/pdfjs-5.4.624/pdf.worker.js';
    loader = getDocument({url: paper.href, isEvalSupported: false});
    const loaded = await loader.promise;
    if (ticket !== generation) return;
    pdf = loaded;
    await drawPage(true);
  } catch {
    if (ticket === generation) message.textContent = 'This manuscript could not be displayed. Download the PDF to read it.';
  } finally {
    if (ticket === generation) opening = false;
  }
}

function showView(reading) {
  reader.hidden = !reading;
  $('.files').hidden = reading;
  notesButton.setAttribute('aria-pressed', String(!reading));
  paperButton.setAttribute('aria-pressed', String(reading));
  if (!reading) return;
  $('#original').href = paper.href;
  frameWidth = pages.clientWidth;
  if (pdf) drawPage();
  else if (!opening) openFile();
}

function selectProof() {
  const hash = location.hash === '#in-progress' ? '#dissonant-canon' : location.hash;
  const selected = choices.find(link => link.hash === hash) ?? choices[0];
  const selectedRecord = $(selected.hash);
  if (selectedRecord === record) return;
  generation++;
  drawing++;
  clearTimeout(resizeTimer);
  loader?.destroy();
  loader = pdf = undefined;
  opening = false;
  picker.value = selected.hash;
  record = selectedRecord;
  paper = record.querySelector('.read-paper');
  for (const choice of choices) {
    const active = choice === selected;
    $(choice.hash).hidden = !active;
    if (active) choice.setAttribute('aria-current', 'location');
    else choice.removeAttribute('aria-current');
  }
  pages.replaceChildren();
  pageNumber = 1;
  zoom.value = 'fit';
  pageControls();
  paperButton.disabled = !paper;
  $('.views').hidden = false;
  $('#file-status').hidden = false;
  $('#file-status').textContent = record.querySelector('h2').textContent;
  $('#activation').hidden = selected.hash !== '#proof-4';
  round = 0;
  if (!$('#activation').hidden) drawGrid();
  showView(Boolean(paper));
}

function turnPage(offset) {
  const target = pageNumber + offset;
  if (!pdf || target < 1 || target > pdf.numPages) return;
  pageNumber = target;
  drawPage(true);
}
previous.addEventListener('click', () => turnPage(-1));
next.addEventListener('click', () => turnPage(1));
pages.addEventListener('keydown', event => {
  if (event.key !== 'ArrowRight' && event.key !== 'ArrowLeft') return;
  event.preventDefault();
  turnPage(event.key === 'ArrowRight' ? 1 : -1);
});
zoom.addEventListener('change', () => drawPage());
new ResizeObserver(() => {
  const width = pages.clientWidth;
  if (reader.hidden || width === frameWidth) return;
  frameWidth = width;
  clearTimeout(resizeTimer);
  if (zoom.value === 'fit') resizeTimer = setTimeout(() => drawPage(), 80);
}).observe(pages);

menu.addEventListener('keydown', event => {
  const direction = {ArrowDown: 1, ArrowUp: -1}[event.key];
  const index = choices.indexOf(event.target);
  if (!direction || index < 0) return;
  event.preventDefault();
  choices[(index + direction + choices.length) % choices.length].focus();
});
paperButton.addEventListener('click', () => showView(true));
notesButton.addEventListener('click', () => showView(false));
document.addEventListener('click', event => {
  const link = event.target.closest('.read-paper');
  if (!link || event.button || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
  event.preventDefault();
  showView(true);
  paperButton.focus();
});
const picker = $('#record-picker');
let group;
for (const item of menu.children) {
  if (item.matches('h2')) {
    group = document.createElement('optgroup');
    group.label = item.textContent;
    picker.append(group);
  } else {
    group.append(new Option(item.textContent, item.hash));
  }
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

// Table 1 of the percolation manuscript, transcribed row by row.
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
$('#step').addEventListener('click', () => {
  round = (round + 1) % 7;
  drawGrid();
});
window.addEventListener('hashchange', selectProof);
selectProof();
