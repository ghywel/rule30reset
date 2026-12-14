'use strict';

const $ = id => document.getElementById(id);
const fmt = n => n.toLocaleString('en-GB');
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const sequence = (n, fn) => Array.from({ length: n }, (_, i) => fn(i));
const rule = (left, middle, right) => left ^ (middle | right);
const ink = '#17232c', paper = '#eef1f1', muted = '#4c606c', blue = '#184bc6';
const mint = '#00725d', coral = '#c23e12', gold = '#ffcb46', sky = '#bedaff';

const walls = [
  ['index', 'The white tail', 'White tail'],
  ['one-orbit', 'One orbit', 'One orbit'],
  ['doubling', 'The doubling step', 'Doubling'],
  ['hearing', 'Hearing from below', 'Hearing'],
  ['computation', 'Lower bounds on computation', 'Computation']
];
const current = Number(document.body.dataset.wall) - 1;
document.querySelector('header').innerHTML = `
  <div class="wrap">
    <a class="brand" href="index.html"><canvas id="brand" width="90" height="50" aria-hidden="true"></canvas>Rule 30</a>
    <nav aria-label="Five walls">${walls.map(([slug, title, short], i) =>
      `<a href="${slug}.html" ${i === current ? 'aria-current="page"' : ''}>${short}</a>`).join('')}</nav>
    <select id="mobileNav" aria-label="Choose a wall">${walls.map(([slug, title],i) =>
      `<option value="${slug}.html" ${i === current ? 'selected' : ''}>${i + 1}. ${title}</option>`).join('')}</select>
    <button class="guide" id="openGuide">Rule guide</button>
  </div>
  <dialog id="guide" aria-labelledby="guideHeading">
    <div class="pair"><h2 id="guideHeading">Three cells make one</h2><button id="closeGuide">Close</button></div>
    <p>Each square is black (1) or white (0). One step in time is a <strong>tick</strong>. To make a new cell, read three parents in the row above it, from left to right.</p>
    <p>Keep the left parent’s colour if the middle and right are both white. Otherwise flip the left parent’s colour.</p>
    <div class="bits" id="trio"></div>
    <p class="note" id="ruleReading" aria-live="polite"></p>
    <p>Try changing a parent. All cells update together. Start with a single black cell on an endless white row and you get this pyramid.</p>
    <canvas class="plot" id="introPlot" role="img" aria-label="The first nine rows from one black cell, with column zero highlighted"></canvas>
    <p>Time runs down. The blue column under the seed is the <strong>centre</strong>. The prize questions ask whether it can eventually repeat, whether half its cells are black in the long run, and how hard it is to calculate a distant bit.</p>
  </dialog>`;
$('mobileNav').onchange = e => location.href = e.target.value;
const previous = walls[(current + 4) % 5], next = walls[(current + 1) % 5];
document.querySelector('footer').innerHTML =
  `<a href="${previous[0]}.html">← ${previous[1]}</a><a href="${next[0]}.html">${next[1]} →</a>`;
$('closeGuide').onclick = () => $('guide').close();
$('openGuide').onclick = () => $('guide').showModal();

// A triangular array. The bit at physical site x in row t has index t + x.
function pyramid(depth) {
  const rows = [[1]];
  for (let t = 1; t <= depth; t++) {
    const prev = rows[t - 1];
    rows.push(sequence(2*t + 1, i => rule(prev[i-2] || 0, prev[i-1] || 0, prev[i] || 0)));
  }
  return rows;
}

// The same update packed into one integer, for inspection at large ticks.
function walkSeed(last, visit) {
  let row = 1n;
  for (let t = 0; t <= last; t++) {
    visit(t, row);
    row = (row << 2n) ^ ((row << 1n) | row);
  }
}

function readout(id, title, ...paragraphs) {
  $(id).innerHTML = `<h3>${title}</h3>` + paragraphs.map(text=>`<p>${text}</p>`).join('');
}
function choose(group, value) {
  for (const b of $(group).querySelectorAll('button')) {
    b.setAttribute('aria-pressed', String(b.value === String(value)));
  }
}

// All drawing coordinates are CSS pixels, including text on high-density screens.
function surface(canvas, h) {
  const width = canvas.clientWidth;
  const ratio = window.devicePixelRatio || 1;
  const height = Math.ceil(h);
  canvas.width = Math.round(width * ratio);
  canvas.height = Math.round(height * ratio);
  canvas.style.height = height + 'px';
  const ctx = canvas.getContext('2d');
  ctx.scale(ratio, ratio);
  function box(x, y, w, h, fill) {
    const snap = value => Math.round(value * ratio) / ratio;
    ctx.fillStyle = fill;
    ctx.fillRect(snap(x), snap(y), snap(x+w)-snap(x), snap(y+h)-snap(y));
  }
  function label(text, x, y, align='center', colour=muted, bold=false) {
    ctx.textAlign = align;
    ctx.textBaseline = 'middle';
    ctx.fillStyle = colour;
    ctx.font = (bold ? '600 ' : '400 ') + (width < 500 ? '11px' : '12px') + ' ui-monospace, monospace';
    ctx.fillText(text, x, y);
  }
  function outline(x, y, w, h, colour=blue, weight=2) {
    ctx.lineWidth = weight;
    ctx.strokeStyle = colour;
    ctx.strokeRect(x, y, w, h);
  }
  function path(points, colour=blue, weight=2, dash=[]) {
    ctx.beginPath();
    ctx.lineWidth = weight;
    ctx.strokeStyle = colour;
    ctx.setLineDash(dash);
    for (const [x,y] of points) ctx.lineTo(x,y);
    ctx.stroke();
    ctx.setLineDash([]);
  }
  function dot(x, y, radius, colour) {
    ctx.fillStyle = colour;
    ctx.beginPath();
    ctx.arc(x, y, radius, 0, 2*Math.PI);
    ctx.fill();
  }
  return { ctx, width, height, box, label, outline, path, dot };
}

function watch(id, draw) {
  const canvas = $(id);
  let width;
  const repaint = () => {
    if (!canvas.clientWidth) return;
    width = canvas.clientWidth;
    draw(canvas, width);
  };
  new ResizeObserver(() => {
    if (width !== canvas.clientWidth) repaint();
  }).observe(canvas);
  repaint();
  return repaint;
}

// Read from the diagram by mouse, touch or keyboard.
// Assign handlers instead of stacking listeners when a canvas is repainted.
function inspect(canvas, locate, select, current, min, max, vertical=false) {
  canvas.classList.add('pick');
  canvas.tabIndex=0;
  canvas.setAttribute('aria-keyshortcuts',vertical?'ArrowUp ArrowDown':'ArrowLeft ArrowRight');
  const read = event => {
    const bounds=canvas.getBoundingClientRect();
    const i=locate(event.clientX-bounds.left,event.clientY-bounds.top);
    if(i>=min && i<=max && i!==current()) select(i);
  };
  canvas.onpointermove = e=>{ if(e.pointerType==='mouse') read(e); };
  canvas.onclick=read;
  canvas.onkeydown = e=>{
    const keys = vertical ? ['ArrowUp','ArrowDown'] : ['ArrowLeft','ArrowRight'];
    if (!keys.includes(e.key)) return;
    e.preventDefault();
    select(clamp(current()+(e.key===keys[0]?-1:1),min,max));
  };
}

function pickRows(canvas, top, step, count, select, current) {
  inspect(canvas,(_,y)=>Math.floor((y-top)/step),select,current,0,count-1,true);
}

function player(id, name, render, delay=360) {
  const parent = $(id);
  parent.classList.add('transport');
  parent.innerHTML = `<button class="play primary">▶ Play</button>
    <button aria-label="Previous ${name}">−</button><button aria-label="Next ${name}">+</button>
    <output></output>`;
  const [play, back, forward] = parent.querySelectorAll('button');
  const status = parent.querySelector('output');
  let timer, value, lower, upper;
  function stop() {
    clearInterval(timer);
    timer = null;
    play.textContent = '▶ Play';
  }
  function paint(n) {
    value=clamp(n,lower,upper);
    back.disabled=value===lower;
    forward.disabled=value===upper;
    status.textContent=name+' '+fmt(value);
    if (forward.disabled) stop();
    render(value);
  }
  function set(n,max=upper,min=lower) {
    stop();
    upper=max;
    lower=min;
    paint(n);
  }
  play.onclick = () => {
    if (timer) return stop();
    if (forward.disabled) paint(lower);
    play.textContent = 'Ⅱ Pause';
    timer = setInterval(() => paint(value+1),delay);
  };
  back.onclick = () => set(value-1);
  forward.onclick = () => set(value+1);
  document.addEventListener('visibilitychange',stop);
  $('openGuide').addEventListener('click',stop);
  return set;
}

// One preview button per example. Keep separate text labels for small screens.
function gallery(id,items,onSelect) {
  const group=$(id);
  group.replaceChildren();
  items.forEach(({title,subtitle,preview},i)=>{
    const b=document.createElement('button');
    b.value=i;
    b.innerHTML=`<strong>${title}</strong><canvas aria-hidden="true" width="320" height="100"></canvas><span>${subtitle}</span>`;
    b.onclick=()=>onSelect(i);
    group.append(b);
    preview(b.querySelector('canvas').getContext('2d'));
  });
}

const demo = pyramid(8);
const logo = $('brand').getContext('2d');
for (let t=0; t<5; t++) demo[t].forEach((v,i) => {
  logo.fillStyle = i === t ? blue : ink;
  if (v) logo.fillRect((i+4-t)*10,t*10,9,9);
});
watch('introPlot', (canvas,w) => {
  const step = Math.min(22,(w-32)/17), start = (w-step*17)/2;
  const s = surface(canvas,step*9+24);
  demo.forEach((row,t) => row.forEach((bit,i) => {
    const shades = i === t ? [sky,blue] : [paper,ink];
    s.box(start + (8 + i-t)*step, t*step,step-1,step-1,shades[bit]);
  }));
  s.label('Centre',w/2,9*step+13,'center',blue,true);
});
const trio = [1,0,0];
$('trio').innerHTML = ['Left','Middle','Right'].map(name =>
  `<button aria-label="${name} parent"></button>`).join('') + '<span>→</span><output aria-label="Child"></output>';
function showRule() {
  $('trio').querySelectorAll('button').forEach((button,i) => {
    button.textContent = trio[i];
    button.setAttribute('aria-pressed', String(!!trio[i]));
    button.onclick = () => { trio[i] ^= 1; showRule(); };
  });
  const value = rule(...trio);
  const child = $('trio').querySelector('output');
  child.classList.toggle('on', !!value);
  child.textContent = value;
  $('ruleReading').textContent = (trio[1] || trio[2] ? 'Flip' : 'Keep') +
    ' the left parent. ' + trio.join('') + ' gives ' + value + '.';
}
showRule();
