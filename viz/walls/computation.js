'use strict';

let method = 'crop', target, result;

// Index each row from -radius to +radius. Before the widest point, missing
// parents are white. After it, all three parents lie in the previous row.
function calculate(n, crop) {
  const rows = [[1]];
  let updates = 0;
  for (let t=1; t<=n; t++) {
    const prev = rows[t-1], mid = (prev.length-1)/2;
    const radius = crop ? Math.min(t,n-t) : t;
    const row = sequence(2*radius+1, i => {
      const j = mid+i-radius;
      return rule(prev[j-1] || 0,prev[j] || 0,prev[j+1] || 0);
    });
    rows.push(row);
    updates += row.length;
  }
  return {rows, updates, bit: rows[n][(rows[n].length-1)/2]};
}

const drawCone = watch('cone',(canvas,w) => {
  if (!result) return;
  const n = target, top = 35;
  const mid = w/2, scale = (w-26)/(2*n+1);
  const s = surface(canvas,top+(n+1)*scale+38);
  const y = t => top+(t+.5)*scale;
  const cropped = method === 'crop';
  s.label('Tick 0',4,15,'left');
  s.label('Seed',mid,15,'center',blue,true);
  const base = y(n)+scale/2;
  if (cropped) {
    // A faint silhouette shows exactly which updates were left out.
    for (let t=0; t<=n; t++) s.box(mid-(t+.5)*scale,top+t*scale,(2*t+1)*scale,scale,'#f6f7f8');
  }
  const gap = scale > 8 ? 1 : 0;
  result.rows.forEach((row,t) => {
    const r = (row.length-1)/2;
    row.forEach((v,i)=>{
      const c = i === r ? (v ? blue : sky) : (v ? ink : '#e6ebed');
      s.box(mid+(i-r-.5)*scale+gap/2,top+t*scale+gap/2,scale-gap,scale-gap,c);
    });
  });
  for (const sign of [1,-1]) {
    s.path([[mid+sign*scale/2,base],[mid+sign*scale*(n/2+.5),y(n/2)]],coral,1.8,[4,3]);
  }
  const size = Math.max(10,scale+3);
  s.outline(mid-size/2,y(n)-size/2,size,size,gold,3);
  s.label('Tick '+n,4,s.height-13,'left');
  s.label('Centre = '+result.bit,mid,s.height-13,'center',blue,true);
});

const drawBars = watch('comparison',(canvas,w) => {
  if (!result) return;
  const s = surface(canvas,110);
  const full = target*(target+2), cropped = target+2*Math.floor(target*target/4);
  for (const [label,y,value,mode] of [['Whole pyramid',20,full,'all'],['Diamond',73,cropped,'crop']]) {
    const colour = mode === method ? blue : muted;
    s.label(label,0,y,'left',colour);
    s.label(fmt(value),w,y,'right',colour,true);
    s.box(0,y+13,w,13,paper);
    s.box(0,y+13,w*value/full,13,colour);
  }
});
function runTarget(n) {
  target = n;
  result = calculate(n,method === 'crop');
  choose('method',method);
  drawCone();
  drawBars();
  const saved = n*(n+2)-result.updates;
  readout('cost',`Tick ${n} · ${result.bit ? 'Black (1)' : 'White (0)'}`,
    `We used <strong>${fmt(result.updates)} updates</strong>. ` +
    (saved ? `The diamond leaves out ${fmt(saved)} cells that cannot affect the answer.`
      : 'The whole pyramid includes every cell the seed can reach, even on the last row.'));
}
const setTarget = player('target','Tick',runTarget,155);
for (const b of $('method').children) b.onclick = () => { method = b.value; setTarget(target); };
setTarget(48,128,4);

const centreBits = new Uint8Array(2**14);
walkSeed(centreBits.length-1, (t,row) => { centreBits[t] = Number((row >> BigInt(t)) & 1n); });
function findPair(k) {
  for (let n=2**(k-1); n<2**k; n++) {
    if (centreBits[n] !== centreBits[n+2**k]) return [n,n+2**k];
  }
  throw new Error('No differing centre bits at this digit length.');
}
let digits, pair, step;
const drawTapes = watch('tapes',(canvas,w) => {
  if (!pair) return;
  const s = surface(canvas,240);
  const pitch = Math.min(49,(w-8)/(digits+1));
  const x = i => w/2 + pitch*(i-digits/2);
  s.label('Start →',4,12,'left');
  s.label(`Step ${step} of ${digits+1}`,w-4,12,'right',blue,true);
  pair.forEach((n,j) => {
    const y = 73+105*j;
    s.label(`Tick ${fmt(n)}`,4,y-34,'left',ink,true);
    s.label('Centre = '+centreBits[n],w-4,y-34,'right',blue,true);
    for (let i=0; i<=digits; i++) {
      const v = n < 2**i ? '□' : String((n >>> i)&1);
      const active = i === step-1;
      const colour = active ? gold : i < step ? sky : paper;
      s.box(x(i)-pitch/2+1,y-19,pitch-2,38,colour);
      s.label(v,x(i),y,'center',i < step ? ink : muted,true);
    }
  });
  s.path([[x(step-1),96],[x(step-1),110]],coral,1.8);
  s.dot(x(step-1),111,3,coral);
  s.label(step > digits ? 'First difference' : 'Same digit',w/2,224,'center',step > digits ? coral : blue,true);
});
const setRead = player('reader','Step',i=>{
  step = i;
  drawTapes();
  const end = i === digits+1;
  readout('bound',end ? 'Blank versus 1' : `${i} matching ${i === 1 ? 'digit' : 'digits'} seen`,
    (end ? 'The two tapes finally differ.' : 'So far the reader has seen exactly the same input on both tapes.') +
    ` The answers differ, so any correct machine must reach this first difference. That costs <strong>at least ${digits+1} steps</strong> on both inputs, including the step that reads it.`);
},490);
function resetTape() {
  digits = Number($('digits').value);
  pair = findPair(digits);
  $('same').textContent = digits;
  setRead(1,digits+1,1);
}
$('digits').oninput = resetTape;
$('last').onclick = () => setRead(digits+1);
resetTape();
