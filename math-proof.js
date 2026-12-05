const menu = document.querySelector('.select-menu');
const choices = [...menu.querySelectorAll('a')];
const dialog = document.querySelector('#reader');
const pages = document.querySelector('#pages');
const zoom = document.querySelector('#zoom');
const message = document.querySelector('#reader-message');
const original = document.querySelector('#original');
const count = document.querySelector('#page-count');
let documentTask;
let pdf;
let revision = 0;
let observedWidth = 0;
let resizeTimer;

function selectProof() {
  const hash = location.hash === '#in-progress' ? '#dissonant-canon' : location.hash;
  const selected = choices.find(link => link.hash === hash) ?? choices[0];
  for (const choice of choices) {
    const active = choice === selected;
    document.querySelector(choice.hash).hidden = !active;
    if (active) choice.setAttribute('aria-current', 'location');
    else choice.removeAttribute('aria-current');
  }
}

menu.addEventListener('keydown', event => {
  const direction = { ArrowDown: 1, ArrowUp: -1 }[event.key];
  const index = choices.indexOf(event.target);
  if (!direction || index < 0) return;
  event.preventDefault();
  choices[(index + direction + choices.length) % choices.length].focus();
});

const pdfModule = () => import('./vendor/pdfjs-5.4.624/pdf.js');
function readerError() {
  message.textContent = 'The manuscript could not be displayed. Use “Open original PDF” to read it.';
}

async function renderPages() {
  if (!dialog.open || !pdf) return;
  const current = ++revision;
  const file = pdf;
  const { TextLayer } = await pdfModule();
  const available = pages.clientWidth - 2 * parseFloat(getComputedStyle(pages).paddingLeft);
  const position = pages.scrollTop / Math.max(pages.scrollHeight, 1);
  const sheet = document.createDocumentFragment();
  try {
    for (let number = 1; number <= file.numPages; number++) {
      if (current !== revision) return;
      const page = await file.getPage(number);
      const scale = zoom.value === 'fit' ? available / page.getViewport({ scale: 1 }).width : Number(zoom.value) * 96 / 72;
      const viewport = page.getViewport({ scale });
      const frame = document.createElement('div');
      frame.className = 'paper-page';
      frame.setAttribute('role', 'group');
      frame.setAttribute('aria-label', 'Page ' + number);
      frame.style.width = viewport.width + 'px';
      frame.style.height = viewport.height + 'px';
      frame.style.setProperty('--total-scale-factor', scale);
      const canvas = document.createElement('canvas');
      canvas.setAttribute('aria-hidden', 'true');
      const pixels = Math.min(window.devicePixelRatio || 1, 2);
      canvas.width = Math.ceil(viewport.width * pixels);
      canvas.height = Math.ceil(viewport.height * pixels);
      const layer = document.createElement('div');
      layer.className = 'textLayer';
      frame.append(canvas, layer);
      sheet.append(frame);
      await page.render({canvasContext: canvas.getContext('2d'), viewport, transform: [pixels, 0, 0, pixels, 0, 0]}).promise;
      if (current !== revision) return;
      await new TextLayer({textContentSource: page.streamTextContent(), container: layer, viewport}).render();
    }
    if (current !== revision) return;
    pages.replaceChildren(sheet);
    pages.scrollTop = position * pages.scrollHeight;
    message.textContent = '';
  } catch {
    if (current === revision) readerError();
  }
}

async function openPaper(link) {
  const current = ++revision;
  document.querySelector('#reader-title').textContent = link.closest('.proof').querySelector('h2').textContent;
  original.href = link.href;
  count.textContent = '';
  zoom.value = 'fit';
  message.textContent = 'Opening manuscript…';
  dialog.showModal();
  observedWidth = pages.clientWidth;
  try {
    const {getDocument, GlobalWorkerOptions} = await pdfModule();
    if (current !== revision) return;
    GlobalWorkerOptions.workerSrc = './vendor/pdfjs-5.4.624/pdf.worker.js';
    documentTask = getDocument({url: link.href, isEvalSupported: false});
    const loaded = await documentTask.promise;
    if (current !== revision) return;
    pdf = loaded;
    count.textContent = pdf.numPages + (pdf.numPages === 1 ? ' page' : ' pages');
    await renderPages();
  } catch {
    if (current === revision) readerError();
  }
}

document.addEventListener('click', event => {
  const link = event.target.closest('.read-paper');
  if (!link || event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey || !dialog.showModal) return;
  event.preventDefault();
  openPaper(link);
});
document.querySelector('#close-reader').addEventListener('click', () => dialog.close());
dialog.addEventListener('close', () => {
  revision++;
  clearTimeout(resizeTimer);
  pdf = undefined;
  documentTask?.destroy();
  documentTask = undefined;
  pages.replaceChildren();
});
zoom.addEventListener('change', renderPages);
new ResizeObserver(() => {
  const width = pages.clientWidth;
  if (width === observedWidth || !dialog.open) return;
  observedWidth = width;
  if (zoom.value === 'fit') {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(renderPages, 100);
  }
}).observe(pages);
window.addEventListener('hashchange', selectProof);
selectProof();
