// Daily Progress charts: priority and novel proofs per day, drawn under the folder tree.
// Counts come from the static list itself (li[data-priority], li[data-novel] inside each
// details#day-YYYY-MM-DD), so the charts cannot drift from the directory.
// Search and badge filters do not change the charts: they always show every title.
{
const list = document.querySelector('.directory-list[data-group-label="day"]');
const host = document.querySelector('#directory');
const MAX_DAYS = 31;            // most recent calendar days drawn
const STORE_KEY = 'daily-progress-charts';
const SVG = 'http://www.w3.org/2000/svg';
const SERIES = [
  {key: 'priority', label: 'Priority proofs', noun: 'priority', badge: 'priority-badge'},
  {key: 'novel', label: 'Novel proofs', noun: 'novel', badge: 'novelty-star'},
];

const element = (name, attributes = {}, text) => {
  const node = document.createElement(name);
  for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
  if (text !== undefined) node.textContent = text;
  return node;
};
const shape = (name, attributes = {}, text) => {
  const node = document.createElementNS(SVG, name);
  for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
  if (text !== undefined) node.textContent = text;
  return node;
};
const rect = (x, y, width, height, className) => shape('rect', {x, y, width: Math.max(0, width), height: Math.max(0, height), class: className});

// Dates are handled as UTC noon so that no time zone can shift a day.
const parseDay = id => new Date(id.slice(4) + 'T12:00:00Z');
const dayKey = date => date.toISOString().slice(0, 10);
const longDate = new Intl.DateTimeFormat('en-US', {month: 'long', day: 'numeric', year: 'numeric', timeZone: 'UTC'});
const shortDate = new Intl.DateTimeFormat('en-US', {month: 'short', day: 'numeric', timeZone: 'UTC'});
const monthName = new Intl.DateTimeFormat('en-US', {month: 'short', timeZone: 'UTC'});

function readDays() {
  const found = new Map();
  for (const folder of list.querySelectorAll('details.subfield[id^="day-"]')) {
    const date = parseDay(folder.id);
    if (Number.isNaN(date.getTime())) continue;
    found.set(dayKey(date), {
      date, folder,
      total: folder.querySelectorAll('li').length,
      priority: folder.querySelectorAll('li[data-priority]').length,
      novel: folder.querySelectorAll('li[data-novel]').length,
    });
  }
  if (!found.size) return [];
  // Fill calendar gaps with empty days so the time axis stays even.
  const keys = [...found.keys()].sort();
  const days = [];
  const end = parseDay('day-' + keys[keys.length - 1]);
  for (let date = parseDay('day-' + keys[0]); date <= end; date = new Date(date.getTime() + 86400000)) {
    days.push(found.get(dayKey(date)) ?? {date, folder: null, total: 0, priority: 0, novel: 0});
  }
  // Running totals count every day, including days older than the window drawn.
  const sum = {priority: 0, novel: 0};
  for (const day of days) {
    day.running = {priority: sum.priority += day.priority, novel: sum.novel += day.novel};
  }
  return days;
}

// At most four intervals, on steps of 1, 2, 5, 10, 20, 25, 50, 100, ...
function scaleFor(maximum) {
  for (let power = 1; ; power *= 10) {
    for (const base of [1, 2, 2.5, 5]) {
      const step = base * power;
      if (!Number.isInteger(step)) continue;
      const count = Math.max(1, Math.ceil(maximum / step));
      if (count <= 4) return {step, top: step * count};
    }
  }
}

function build() {
  const all = readDays();
  if (!all.length) return;
  const days = all.slice(-MAX_DAYS);
  let mode = 'running';           // default view; a visitor's own choice is remembered
  let stored = {};
  try { stored = JSON.parse(localStorage.getItem(STORE_KEY)) ?? {}; } catch { /* private mode */ }
  if (stored.mode === 'daily') mode = 'daily';

  const section = element('section', {class: 'progress-charts', 'aria-label': 'Priority and novel proofs by day'});
  const bar = element('div', {class: 'progress-charts-bar'});
  const windowNote = all.length > days.length ? ` (last ${days.length} days)` : '';
  bar.append(element('h2', {class: 'progress-charts-title'}, 'Proofs by day' + windowNote));
  const modes = element('div', {class: 'index-filters', role: 'group', 'aria-label': 'Chart view'});
  const modeButtons = [['running', 'Running total'], ['daily', 'Per day']].map(([key, label]) => {
    const button = element('button', {class: 'index-filter', type: 'button', 'data-mode': key}, label);
    button.addEventListener('click', () => { mode = key; save(); render(); });
    return button;
  });
  modes.append(...modeButtons);
  const collapse = element('button', {class: 'directory-button progress-charts-collapse', type: 'button'});
  collapse.addEventListener('click', () => {
    section.toggleAttribute('data-collapsed');
    save();
    render();
  });
  bar.append(modes, collapse);
  if (stored.collapsed) section.setAttribute('data-collapsed', '');

  const grid = element('div', {class: 'progress-charts-grid'});
  const charts = SERIES.map(series => {
    const figure = element('fieldset', {class: 'progress-chart', 'data-series': series.key});
    const legend = element('legend');
    const total = all[all.length - 1].running[series.key];
    legend.append(element('span', {class: series.badge, 'aria-hidden': 'true'}), series.label + ' ',
      element('span', {class: 'progress-chart-total'}, `(${total} total)`));
    const plot = element('div', {class: 'progress-chart-plot'});
    const svg = shape('svg', {role: 'img'});
    const tip = element('div', {class: 'progress-chart-tip', hidden: ''});
    plot.append(svg, tip);
    // The same numbers as a table, for screen readers and for copying.
    const table = element('table', {class: 'visually-hidden'});
    table.append(element('caption', {}, `${series.label} by day`));
    const head = element('tr');
    head.append(element('th', {scope: 'col'}, 'Day'), element('th', {scope: 'col'}, 'That day'), element('th', {scope: 'col'}, 'Running total'));
    table.append(head);
    for (const day of days) {
      const row = element('tr');
      row.append(element('th', {scope: 'row'}, longDate.format(day.date)), element('td', {}, day[series.key]), element('td', {}, day.running[series.key]));
      table.append(row);
    }
    figure.append(legend, plot, table);
    grid.append(figure);
    return {series, plot, svg, tip};
  });
  section.append(bar, grid);
  list.after(section);

  function save() {
    try { localStorage.setItem(STORE_KEY, JSON.stringify({mode, collapsed: section.hasAttribute('data-collapsed')})); } catch { /* private mode */ }
  }

  function openDay(day) {
    if (!day.folder || day.folder.hidden) return;
    day.folder.open = true;
    const summary = day.folder.querySelector('summary');
    summary.scrollIntoView({block: 'nearest'});
    summary.focus();
  }

  function draw({series, plot, svg, tip}) {
    const width = Math.floor(plot.clientWidth);
    const height = Math.floor(plot.clientHeight);
    if (width < 120 || height < 60) return;
    const key = series.key;
    const value = day => mode === 'running' ? day.running[key] : day[key];
    const maximum = Math.max(...days.map(value));
    const {step, top} = scaleFor(maximum);
    const left = 12 + String(top).length * 6;   // room for the widest tick label
    const field = {x: left, y: 4, width: width - left - 2, height: height - 4 - 30};
    const headroom = 16;                         // keeps the tallest value label inside the field
    const inner = {x: field.x + 2, y: field.y + 2, width: field.width - 4, height: field.height - 4};
    const base = inner.y + inner.height;
    const y = amount => Math.round(base - amount / top * (inner.height - headroom));
    const slot = inner.width / days.length;
    const centre = index => inner.x + slot * (index + .5);
    // Keep every bar's value visible whenever there is enough horizontal room.
    // On narrow/mobile charts, retain the peak and latest labels to avoid collisions.
    const labelAll = slot >= 26;

    svg.replaceChildren();
    svg.setAttribute('viewBox', `0 0 ${width} ${height}`);
    svg.setAttribute('aria-label', mode === 'running'
      ? `${series.label}, running total: ${value(days[days.length - 1])} by ${longDate.format(days[days.length - 1].date)}.`
      : `${series.label} per day from ${longDate.format(days[0].date)} to ${longDate.format(days[days.length - 1].date)}. Most in one day: ${maximum}.`);

    // Sunken field: dark edges above and left, light edges below and right.
    svg.append(
      rect(field.x, field.y, field.width, field.height, 'pc-bevel-light'),
      rect(field.x, field.y, field.width - 1, field.height - 1, 'pc-bevel-dark'),
      rect(field.x + 1, field.y + 1, field.width - 2, field.height - 2, 'pc-bevel-mid'),
      rect(field.x + 1, field.y + 1, field.width - 3, field.height - 3, 'pc-bevel-darker'),
      rect(inner.x, inner.y, inner.width, inner.height, 'pc-field'));

    for (let amount = 0; amount <= top; amount += step) {
      const at = y(amount) - .5;
      if (amount) svg.append(shape('line', {x1: inner.x, x2: inner.x + inner.width, y1: at, y2: at, class: 'pc-grid'}));
      svg.append(shape('line', {x1: field.x - 4, x2: field.x, y1: at, y2: at, class: 'pc-axis'}),
        shape('text', {x: field.x - 6, y: at + 4, 'text-anchor': 'end', class: 'pc-tick-label'}, amount));
    }

    // Day numbers under every slot that has room; the month under its first day.
    const every = Math.ceil(16 / slot);
    days.forEach((day, index) => {
      const x = Math.round(centre(index));
      const firstOfMonth = index === 0 || day.date.getUTCDate() === 1;
      if (index % every === 0 || index === days.length - 1 && every === 1) {
        svg.append(shape('text', {x, y: field.y + field.height + 12, 'text-anchor': 'middle', class: 'pc-tick-label'}, day.date.getUTCDate()));
      }
      if (firstOfMonth) {
        svg.append(shape('text', {x: Math.round(inner.x + slot * index + 1), y: field.y + field.height + 25, class: 'pc-month-label'},
          `${monthName.format(day.date)} ${day.date.getUTCFullYear()}`));
      }
    });

    const marks = shape('g');
    const labels = shape('g');
    const peak = days.findIndex(day => value(day) === maximum);
    const labelled = index => value(days[index]) > 0 && (labelAll || index === peak || index === days.length - 1);

    // Both views draw bars: per-day counts, or the total reached by each day.
    {
      const barWidth = Math.max(5, Math.min(34, Math.round(slot * .62)));
      days.forEach((day, index) => {
        const amount = value(day);
        if (!amount) return;
        const x = Math.round(centre(index) - barWidth / 2);
        const topEdge = Math.min(y(amount), base - 3);   // a single proof still shows as a 3px bar
        const tall = base - topEdge;
        marks.append(rect(x, topEdge, barWidth, tall, 'pc-outline'), rect(x + 1, topEdge + 1, barWidth - 2, tall - 1, 'pc-fill'));
        if (barWidth >= 7 && tall >= 5) {
          marks.append(rect(x + 1, topEdge + 1, barWidth - 2, 1, 'pc-lit'), rect(x + 1, topEdge + 1, 1, tall - 1, 'pc-lit'),
            rect(x + barWidth - 2, topEdge + 1, 1, tall - 1, 'pc-shade'));
        }
        if (labelled(index)) labels.append(shape('text', {x: Math.round(centre(index)), y: topEdge - 4, class: 'pc-value-label'}, amount));
      });
    }
    svg.append(shape('line', {x1: inner.x, x2: inner.x + inner.width, y1: base - .5, y2: base - .5, class: 'pc-axis'}));

    // One full-height hit strip per day: hover for the numbers, click to open the folder.
    const hits = shape('g');
    days.forEach((day, index) => {
      const group = shape('g', {class: 'pc-slot'});
      const hit = rect(inner.x + slot * index, inner.y, slot, inner.height, 'pc-hit');
      group.append(hit);
      hit.addEventListener('pointerenter', () => {
        group.setAttribute('data-active', '');
        const heading = element('b', {}, longDate.format(day.date));
        const line = mode === 'running'
          ? `${day.running[key]} ${series.noun} so far (+${day[key]} that day)`
          : `${day[key]} ${series.noun} of ${day.total} ${day.total === 1 ? 'proof' : 'proofs'}`;
        tip.replaceChildren(heading, line);
        tip.hidden = false;
        const x = centre(index);
        const toLeft = x > width / 2;
        tip.style.left = toLeft ? '' : `${Math.round(x + slot / 2 + 4)}px`;
        tip.style.right = toLeft ? `${Math.round(width - x + slot / 2 + 4)}px` : '';
        tip.style.top = `${inner.y + 4}px`;
      });
      hit.addEventListener('pointerleave', () => { group.removeAttribute('data-active'); tip.hidden = true; });
      hit.addEventListener('click', () => openDay(day));
      hits.append(group);
    });
    // Order: highlight strips under the marks, labels on top; strips still take the pointer.
    svg.append(hits, marks, labels);
    marks.setAttribute('pointer-events', 'none');
    labels.setAttribute('pointer-events', 'none');
  }

  function render() {
    const collapsed = section.hasAttribute('data-collapsed');
    collapse.textContent = collapsed ? 'Show charts' : 'Hide charts';
    collapse.setAttribute('aria-expanded', String(!collapsed));
    for (const button of modeButtons) button.setAttribute('aria-pressed', String(button.dataset.mode === mode));
    if (!collapsed) charts.forEach(draw);
  }

  render();
  let frame = 0;
  new ResizeObserver(() => {
    cancelAnimationFrame(frame);
    frame = requestAnimationFrame(render);
  }).observe(grid);
}

if (list && host) build();
}
