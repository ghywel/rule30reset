'use strict';

const horizon = 64;
const ordinary = pyramid(horizon + 1);
let sampleNumber = 83, layer = 'D', age = horizon, historyRows;
function compare(start) {
  // A margin of one more horizon keeps the entire visible rectangle exact.
  const centre = 2*horizon, size = centre*2+1;
  let state = sampleNumber;
  let a = sequence(size, i => {
    const x = i - centre;
    if (start === 'prize') return Number(x === 1 || x === 2);
    if (start === 'white') return 0;
    if (start === 'alternating') return i & 1;
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    return state >>> 31;
  });
  let b = a.slice(), record = 0;
  b[centre] ^= 1;
  const advance = row => row.map((bit,i) => rule(row[i-1] || 0, bit, row[i+1] || 0));
  const windowOf = row => row.slice(horizon, 3*horizon+1);
  return sequence(horizon+1, () => {
    const A = windowOf(a), B = windowOf(b), D = A.map((v,i) => v ^ B[i]);
    const left = D.indexOf(1)-horizon, right = D.lastIndexOf(1)-horizon;
    record = Math.min(record,left);
    a = advance(a);
    b = advance(b);
    return {A,B,D,left,right,record};
  });
}

const drawDamage = watch('damage', (canvas,w) => {
  if (!historyRows) return;
  const margin = 36, top = 35;
  const step = (w-margin-7)/(2*horizon+1), dy = Math.max(4.1,step);
  const x = i => margin+(i+horizon+.5)*step, y = t => top+(t+.5)*dy;
  const s = surface(canvas,top+(horizon+1)*dy+24);
  const diff = layer === 'D';
  s.label('← 64 west', margin,14,'left');
  s.label('Flip',x(0),14,'center',blue,true);
  s.label('64 east →',w-7,14,'right');
  s.label('Tick', 0,14,'left');
  s.label('Distance from flip (cells)',x(0),s.height-9);
  historyRows.forEach((row,t) => {
    row[layer].forEach((v,i) => {
      const colour = v ? (diff ? blue : ink) : paper;
      s.box(margin+i*step,top+t*dy,step,dy,t<=age ? colour : (v ? '#dde5eb' : '#f5f7f8'));
    });
    if (Math.abs(t-age) > 3 && t%8 === 0) s.label(t,margin-9,y(t),'right');
  });
  if ($('start').value === 'prize') {
    s.outline(x(1)-step/2, top,step,dy*(horizon+1),gold,1.6);
  }
  const path = [];
  historyRows.slice(0,age+1).forEach(({record},t) => {
    if (t) path.push([x(historyRows[t-1].record),y(t)]);
    path.push([x(record),y(t)]);
  });
  s.path(path, '#fff', 4);
  s.path(path, mint,2.4);
  s.label(age,margin-9,y(age),'right',coral,true);
  s.path([[margin,y(age)],[w-7,y(age)]],coral,1,[3,3]);
  const row = historyRows[age];
  for (const pos of [row.left,row.right]) {
    s.dot(x(pos),y(age),5.2,'white');
    s.dot(x(pos),y(age),3.6,coral);
  }
  pickRows(canvas,top,dy,horizon+1,t=>setAge(t));
});

const position = x => x === 0 ? 'at the flip' : Math.abs(x) + (x < 0 ? ' west' : ' east');
function updateDamage() {
  choose('layers',layer);
  $('layerKey').textContent = layer === 'D' ? 'Different' : 'Black cell';
  $('layerKey').style.setProperty('--c',layer === 'D' ? blue : ink);
  const {record,left,right} = historyRows[age];
  let message = `The leftmost difference is ${position(left)}. The rightmost is ${position(right)}.`;
  if ($('start').value === 'prize') {
    const from = ordinary[age][age], to = ordinary[age+1][age+1];
    message += ` The gold column is site 0. The two copies ${from === to ? 'agree' : 'differ'} there. The seed’s centre goes from ${from} to ${to}.`;
  } else if (left > record) {
    message += ` The difference has retreated ${left-record} cells from the record.`;
  } else if (age) {
    message += ' The left edge is at its furthest extent so far.';
  }
  readout('reach',`West record · ${-record} ${record === -1 ? 'cell' : 'cells'}`,message);
  drawDamage();
}
const setAge = player('age','Tick', t=>{ age=t; updateDamage(); },135);
function loadRow() {
  historyRows = compare($('start').value);
  setAge(age,horizon,0);
}
$('start').onchange = loadRow;
$('sample').onclick = () => { sampleNumber++; $('start').value = 'random'; loadRow(); };
for (const b of $('layers').children) b.onclick = () => { layer = b.value; updateDamage(); };
loadRow();

// At time t the observed sites use only the initial bits n-1-t through n+t.
// The least significant bit is the westernmost input.
function information(n) {
  const starts = 4**n, counts = new Uint32Array(starts);
  for (let row=0; row<starts; row++) {
    let state = row, word = 0;
    for (let t=0; t<n; t++) {
      word = word*4 + ((state >>> (n-1)) & 3);
      state = (state << 1) ^ (state | (state >>> 1));
    }
    counts[word]++;
  }
  let total = 0, entropy = 0;
  for (const count of counts) if (count) {
    total++;
    entropy += count/starts * Math.log2(starts/count);
  }
  return {n, starts, total, possible: Math.log2(total), entropy};
}

const samples = sequence(9,i=>information(i+1));
const drawInformation = watch('information', (canvas,w) => {
  const n = Number($('length').value);
  const s = surface(canvas,300);
  const x = i => 34+(w-52)*(i-1)/8, y = bits => 248-bits*16;
  s.label('Bits',0,12,'left');
  s.box(x(n)-11,y(14),22,224,'#eef3ff');
  for (let i=0; i<=14; i+=2) {
    s.path([[x(1),y(i)],[x(9),y(i)]],'#dde4e8',1);
    s.label(i,22,y(i),'right');
  }
  samples.forEach(({n:i}) => s.label(i,x(i),264,'center',i === n ? blue : muted,i === n));
  s.label('Rows read',w/2,289);
  for (const [field,c] of [['possible',blue],['entropy',mint],['n',ink]]) {
    const points = samples.map(v=>[x(v.n),y(v[field])]);
    s.path(points,c,2);
    points.forEach(([u,v],i)=>s.dot(u,v,i === n-1 ? 4.7 : 2.6,c));
  }
  const {total,starts,possible,entropy} = samples[n-1];
  $('size').textContent = n;
  readout('records',`${fmt(total)} different records`,
    `${fmt(starts)} possible starts give <strong>${fmt(total)}</strong> two-column records, compared with ${fmt(2**n)} for one column. That’s ${possible.toFixed(2)} bits for the possible records and ${entropy.toFixed(2)} bits on average, against ${n} for one column.`);
  canvas.classList.add('pick');
  canvas.onclick = e => {
    $('length').value = clamp(Math.round(1+(e.clientX-canvas.getBoundingClientRect().left-34)*8/(w-52)),1,9);
    drawInformation();
  };
});
$('length').oninput = drawInformation;
