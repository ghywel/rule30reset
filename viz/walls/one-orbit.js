'use strict';

const seeds = [3,17,20,46,242,1622,10483,13001,24448,31176,34429];
const orbit = [], prefix = [0];
const radius = 36;
const mask = (1n << 73n) - 1n;
walkSeed(34460, (t, row) => {
  const offset = BigInt(t-radius);
  orbit.push((row >> offset) & mask);
  prefix.push(prefix[t]+Number((row >> BigInt(t)) & 1n));
});
function site(t,x) {
  return Number((orbit[t] >> BigInt(radius+x)) & 1n);
}
function gapWidth(t) {
  let w=0;
  while(w<radius && !site(t,-w-1)) w++;
  return w;
}
for(const t of seeds) {
  const w = gapWidth(t);
  $('example').add(new Option(`${w} white ${w===1?'cell':'cells'} · tick ${fmt(t)}`, t));
}
$('example').value=34429;
let start, width, tick, erased, replay = false;
// The western half is driven by the original centre readings. As in the first
// wall, only black centre ticks prescribe what the western neighbour must be.
function restartWest() {
  const size = width+8;
  let row = Array(size).fill(0);
  return sequence(width+5, i=>{
    row[0] = site(start+i,0);
    const current = row;
    row = current.map((v,d)=>rule(current[d+1]||0,v,current[d-1]||0));
    return current;
  });
}
function drawGap(canvas,w) {
  if (tick===undefined) return;
  const before=Math.min(start,4);
  const left=-width-7, right=8, n=right-left+1;
  const rows=before+width+5, top=36, axis=w<460 ? 49:62;
  const unit=Math.min(29,(w-axis-6)/n, 448/rows);
  const x0=axis+(w-axis-n*unit)/2;
  const x=j=>x0+(j-left)*unit;
  const y=t=>top+(t-start+before)*unit;
  const s=surface(canvas,top+rows*unit+10);
  const gap=unit>=9 ? .9 : 0;
  for(let t=start-before;t<=start+width+4;t++){
    for(let j=left;j<=right;j++){
      const bit=replay && t>=start && j<0 ? erased[t-start][-j] : site(t,j);
      const fill=j===0 ? [sky,blue][bit] : bit ? ink : paper;
      s.box(x(j),y(t),unit-gap,unit-gap,fill);
    }
  }
  s.label('Tick',x0-16,15,'right');
  const positions = [0,left,right,-width-1];
  const used=[];
  for (const j of positions){
    const a=x(j)+unit/2;
    if(used.every(v=>Math.abs(v-a)>30)){
      s.label(j,a,15,'center',j===0?blue:muted,j===0);
      used.push(a);
    }
  }
  for(let j=left;j<=right;j+=2) s.box(x(j)+unit/2,top-5,1,4,'#98abb4');
  const labels=[];
  for (const t of [tick,start,start+width,start-before,start+width+4]) {
    const pos=y(t)+unit/2;
    if(labels.every(v=>Math.abs(v-pos)>15)) {
      s.label(fmt(t),x0-8,pos,'right',t===tick?coral:muted,t===tick);
      labels.push(pos);
    }
  }
  s.outline(x(0),top,unit,rows*unit,blue,1);
  s.box(x(-width),y(start),unit*width-gap,unit-gap,gold);
  s.outline(x(-width-1),y(start),unit,unit,coral,2);
  if (replay) {
    s.path([[x(left),y(start)-1],[x(0),y(start)-1]],mint,2);
    s.outline(x(-1),y(tick),unit,unit,mint,2);
  }
  const a=[x(-width)+unit/2,y(start)+unit/2];
  const b=[x(0)+unit/2,y(start+width)+unit/2];
  s.path([a,b],'#ffffff',2.7);
  s.path([a,b],coral,1.7,[4,3]);
  const position=tick-start-width;
  s.outline(x(position)-1,y(tick)-1,unit+1,unit+1,'#fff',4);
  s.outline(x(position)-1,y(tick)-1,unit+1,unit+1,coral,2.4);
  s.path([[x0-6,y(tick)+unit/2],[x0,y(tick)+unit/2]],coral,2);
  pickRows(canvas,top,unit,rows,i=>setTime(clamp(start-before+i,start,start+width)));
}
const paintGap=watch('gap',drawGap);
const setTime=player('time','Tick',t=>{
  tick=t;
  paintGap();
  if (replay) {
    const west=erased[t-start][1], required=site(t+1,0);
    const test=site(t,0) ?
      `It predicts ${1-west} next at the centre. The real answer is ${required}. <b>${required===1-west?'Pass':'First failure'}.</b>` :
      'The centre is white. There is no check on this tick.';
    $('comparison').innerHTML=`We restart at the green line. The green box is the new left neighbour (${west}). ${test}`;
  }
  const target=start+width;
  const detail=`At tick ${fmt(start)}, site −${width+1} is black. The next ${width} ${width===1?'cell is':'cells are'} white.`;
  if(t<target) {
    readout('result',`${t-start} of ${width} ticks`,detail + ` Read the centre at tick <b>${fmt(target)}</b>.`);
  } else {
    const hit=site(t,0);
    readout('result',hit?`A mark of width ${width}`:'The gap misses',detail+
      ` The centre is <b>${hit?'black':'white'}</b> at tick ${fmt(t)}.`);
  }
},430);
function showExample() {
  start=Number($('example').value);
  width=gapWidth(start);
  erased=restartWest();
  setTime(start+width,start+width,start);
}
$('start').onclick=()=>setTime(start);
$('end').onclick=()=>setTime(start+width);
$('example').onchange=showExample;
$('erase').onclick=()=>{
  replay=!replay;
  $('erase').setAttribute('aria-pressed',String(replay));
  $('erase').textContent=replay?'Return to the original orbit':'Replay with the left side erased';
  if(!replay) $('comparison').textContent='Try the gap of 18. The starting gap alone cannot tell you the outcome.';
  setTime(tick);
};
showExample();

const exponents=sequence(12,i=>4+i);
let coins;
function drawBalance(canvas,w) {
  if (!coins) return;
  const s=surface(canvas,252);
  const l=45, r=w-25, top=14, bottom=213;
  const x=k=>l+(r-l)*(k-4)/11;
  const y=p=>bottom-p*(bottom-top);
  const k=Number($('power').value);
  for(const p of [0,.25,.5,.75,1]){
    s.label(100*p+'%',l-8,y(p),'right');
    s.path([[l,y(p)],[r,y(p)]],p===.5?muted:'#d9e1e1',1,p===.5?[4,5]:[]);
  }
  for(const a of w<480?[4,8,12,15]:[4,6,8,10,12,15]) s.label(fmt(2**a),x(a),bottom+21);
  for(const series of coins) s.path(exponents.map((a,i)=>[x(a),y(series[i])]),'#b2bfc7',1.4);
  const point=a=>[x(a),y(prefix[2**a]/2**a)];
  s.path(exponents.map(point),blue,2.6);
  s.path([[x(k),top],[x(k),bottom]],blue,1,[3,4]);
  s.dot(...point(k),6,'white');
  s.dot(...point(k),4.5,blue);
  const n=2**k;
  $('count').textContent=fmt(n);
  const delta=prefix[n]-n/2;
  const difference=delta ? `${fmt(Math.abs(delta))} ${delta>0?'above':'below'} half the sample` : 'exactly half the sample';
  readout('share',(100*prefix[n]/n).toFixed(3)+'% black',
    `The centre is black ${fmt(prefix[n])} times in ticks 0 to ${fmt(n-1)}. That is ${difference}.`);
}
const paintBalance=watch('balance',drawBalance);
function resample() {
  coins=sequence(6,()=>{
    let heads=0, tossed=0;
    return exponents.map(k=>{
      const n=2**k;
      while(tossed<n) {
        heads += Math.random()<.5 ? 1 : 0;
        tossed++;
      }
      return heads/n;
    });
  });
  paintBalance();
}
$('power').oninput=paintBalance;
$('resample').onclick=resample;
resample();
