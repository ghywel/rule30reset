'use strict';

const horizon = 64;
const ordinary = pyramid(horizon + 1);
let sampleNumber = 83, layer = 'D', age = horizon, historyRows;
let siteIndex=0;
const changes=new Set();
function compare(start,edits=changes) {
  // A margin of one more horizon keeps the entire visible rectangle exact.
  const centre = 2*horizon, size = centre*2+1;
  let state = sampleNumber;
  let a = sequence(size, i => {
    const x = i - centre;
    if (start === 'prize') return Number(x === 1 || x === 2);
    if (start === 'black') return 1;
    if (start === 'blocks') return (i>>1)&1;
    if (start === 'white') return 0;
    if (start === 'alternating') return i & 1;
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    return state >>> 31;
  });
  for(const x of edits) a[centre+x]^=1;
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
  if (!changes.size && $('start').value === 'prize') {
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
  s.outline(x(siteIndex)-step/2-1,y(age)-dy/2-1,step+2,dy+2,coral,1.8);
  const i=siteIndex+horizon;
  const label=siteIndex===0?'the flip':`${Math.abs(siteIndex)} ${Math.abs(siteIndex)===1?'cell':'cells'} ${siteIndex<0?'west':'east'}`;
  const cell=v=>v?'black':'white';
  const parents=key=>historyRows[age-1][key].slice(i-1,i+2).join('');
  const reason=age>0 && i>0 && i<2*horizon?
    ` Parents (left to right) give ${parents('A')} → ${row.A[i]} and ${parents('B')} → ${row.B[i]}.`:'';
  $('reading').textContent=`Tick ${age} · ${label} · Original ${cell(row.A[i])}, flipped run ${cell(row.B[i])}. They ${row.D[i]?'differ':'agree'} here.`+reason;
  inspect(canvas,(u,v)=>{
    const t=Math.floor((v-top)/dy);
    if(t<0||t>horizon) return -1;
    const site=clamp(Math.floor((u-margin)/step)-horizon,-horizon,horizon);
    if(site!==siteIndex) {
      siteIndex=site;
      if(t===age) drawDamage();
    }
    return t;
  },setAge,()=>age,0,horizon,true);
});

const position = x => x === 0 ? 'at the flip' : Math.abs(x) + (x < 0 ? ' west' : ' east');
function updateDamage() {
  choose('layers',layer);
  $('layerKey').textContent = layer === 'D' ? 'Different' : 'Black cell';
  $('layerKey').style.setProperty('--c',layer === 'D' ? blue : ink);
  const {record,left,right} = historyRows[age];
  let message = `The leftmost difference is ${position(left)}. The rightmost is ${position(right)}.`;
  if (!changes.size && $('start').value === 'prize') {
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
const modes=['white','alternating','random','black','blocks','prize'];
function previews(){
  gallery('backgrounds',modes.map((key,index)=>{
    const rows=compare(key,[]);
    return {
      title:['All white','Alternating','Mixed','All black','Pairs of colours','Two to three'][index],
      subtitle:`West record · ${-rows.at(-1).record} cells`,
      preview(ctx){
        ctx.fillStyle=paper;
        ctx.fillRect(0,0,320,100);
        ctx.fillStyle=blue;
        rows.forEach(({D},t)=>D.forEach((v,j)=>{if(v)ctx.fillRect(j*320/129,t*100/65,2.6,1.6);}));
      }
    };
  }),i=>{ $('start').value=modes[i]; layer='D'; loadRow(); });
}
const editors=sequence(9,i=>{
  const b=document.createElement('button');
  b.setAttribute('aria-label','Black at offset '+(i-4));
  b.onclick=()=>{
    if(changes.has(i-4)) changes.delete(i-4); else changes.add(i-4);
    loadRow(false);
  };
  $('neighbours').append(b);
  return b;
});
function loadRow(reset=true) {
  if(reset) changes.clear();
  const mode=$('start').value;
  choose('backgrounds',changes.size?-1:modes.indexOf(mode));
  historyRows=compare(mode);
  siteIndex=mode==='prize'&&!changes.size?1:0;
  editors.forEach((b,i)=>{
    const v=historyRows[0].A[horizon+i-4];
    b.textContent=v;
    b.setAttribute('aria-pressed',!!v);
  });
  $('editCount').textContent=changes.size?`Edited cells · ${changes.size}. Pick a pattern to reset.`:'Centre outlined in orange. Black is 1.';
  setAge(horizon,horizon,0);
}
previews();
$('start').onchange = loadRow;
$('sample').onclick = () => { sampleNumber++; previews(); $('start').value = 'random'; loadRow(); };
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
let lengthRead=7, perRow=false;
const drawInformation = watch('information', (canvas,w) => {
  const n=lengthRead;
  choose('units',perRow?'rate':'all');
  const s = surface(canvas,300);
  const x = i => 34+(w-52)*(i-1)/8, y = bits => perRow ? 248-(bits-.9)*195 : 248-bits*16;
  s.label(perRow?'Bits / row':'Bits',0,10,'left');
  s.box(x(n)-11,24,22,224,'#eef3ff');
  for (const i of perRow?[1,1.2,1.4,1.6,1.8,2]:[0,2,4,6,8,10,12,14]) {
    s.path([[x(1),y(i)],[x(9),y(i)]],'#dde4e8',1);
    s.label(i,22,y(i),'right');
  }
  samples.forEach(({n:i}) => s.label(i,x(i),264,'center',i === n ? blue : muted,i === n));
  s.label('Rows read',w/2,289);
  for (const [field,c] of [['possible',blue],['entropy',mint],['n',ink]]) {
    const points = samples.map(v=>[x(v.n),y(v[field]/(perRow?v.n:1))]);
    s.path(points,c,2);
    points.forEach(([u,v],i)=>s.dot(u,v,i === n-1 ? 4.7 : 2.6,c));
  }
  const {total,starts,possible,entropy} = samples[n-1];
  $('size').textContent = n===1?'One row read':n+' rows read';
  readout('records',`${fmt(total)} different records`,
    `${fmt(starts)} possible starts give <strong>${fmt(total)}</strong> two-column records, compared with ${fmt(2**n)} for one column. That’s ${(possible/(perRow?n:1)).toFixed(2)} bits for the possible records and ${(entropy/(perRow?n:1)).toFixed(2)} bits on average, against ${perRow?1:n} for one column${perRow?' per row':''}.`);
  inspect(canvas,u=>Math.round(1+(u-34)*8/(w-52)),i=>{lengthRead=i;drawInformation();},()=>lengthRead,1,9);
});
for (const b of $('units').children) b.onclick=()=>{perRow=b.value==='rate';drawInformation();};
