'use strict';

let method='crop', target=64, depth=64, site=0, pinned=false, result, cropped;
const seed=pyramid(128);

// Keep the intersection of the forward cone of the seed and the backward
// cone of (site,n). Missing parents outside the seed cone are always white.
function calculate(n,crop,column=0) {
  const rows=[[1]], starts=[0];
  let updates=0;
  for(let t=1;t<=n;t++){
    const lo=crop?Math.max(-t,column-(n-t)):-t;
    const hi=crop?Math.min(t,column+(n-t)):t;
    const prev=rows[t-1];
    const row=sequence(hi-lo+1,i=>{
      const j=lo+i-starts[t-1];
      return rule(prev[j-1]||0,prev[j]||0,prev[j+1]||0);
    });
    rows.push(row);
    starts.push(lo);
    updates+=row.length;
  }
  return {rows,starts,updates,bit:rows[n][column-starts[n]]};
}
const drawCone=watch('cone',(canvas,w)=>{
  if(!result) return;
  const top=34, mid=w/2, scale=(w-28)/(2*depth+1);
  const s=surface(canvas,top+(depth+1)*scale+36);
  const y=t=>top+(t+.5)*scale, x=i=>mid+i*scale;
  s.label('Tick 0',3,14,'left');
  s.label('Seed',mid,14,'center',blue,true);
  const gap=scale>8?1:0;
  for(let t=0;t<=depth;t++){
    seed[t].forEach((v,i)=>{
      const col=i-t;
      const active=t<=target && (method==='all' || Math.abs(site-col)<=target-t);
      const c=active?(col===0?(v?blue:sky):(v?ink:'#e4eaed')):
        col===0?(v?'#93b4f0':'#d8e7ff'):(v?'#d0d9de':'#f6f8f9');
      s.box(x(col)-(scale-gap)/2,y(t)-(scale-gap)/2,scale-gap,scale-gap,c);
    });
  }
  for(const sign of [1,-1]){
    const t=(target+sign*site)/2;
    s.path([[x(site+sign*.5),y(target)+scale/2],[x(sign*(t+.5)),y(t)]],coral,1.8,[4,3]);
  }
  const size=Math.max(9,scale+3);
  s.outline(x(site)-size/2,y(target)-size/2,size,size,gold,3);
  s.label('Tick '+depth,3,s.height-12,'left');
  s.label('Site 0',mid,s.height-12,'center',blue,true);
  canvas.tabIndex=0;
  canvas.classList.add('pick');
  function point(e,hold){
    const bounds=canvas.getBoundingClientRect();
    const t=Math.floor((e.clientY-bounds.top-top)/scale);
    const col=Math.round((e.clientX-bounds.left-mid)/scale);
    if(t<1 || t>depth || Math.abs(col)>t) return;
    if(hold || t!==target || site!==col) runTarget(t,col,hold);
  }
  canvas.onpointermove=e=>{if(!pinned && e.pointerType==='mouse') point(e,false);};
  canvas.onclick=e=>point(e,true);
  canvas.onkeydown=e=>{
    const d={ArrowLeft:[0,-1],ArrowRight:[0,1],ArrowUp:[-1,0],ArrowDown:[1,0]}[e.key];
    if(!d) return;
    e.preventDefault();
    const t=clamp(target+d[0],1,depth);
    runTarget(t,clamp(site+d[1],-t,t),true);
  };
});
const drawBars=watch('comparison',(canvas,w)=>{
  if(!result) return;
  const s=surface(canvas,110), full=target*(target+2);
  for(const [label,y,value,mode] of [['Whole pyramid',20,full,'all'],['Target region',73,cropped.updates,'crop']]){
    const colour=mode===method?blue:muted;
    s.label(label,0,y,'left',colour);
    s.label(fmt(value),w,y,'right',colour,true);
    s.box(0,y+13,w,13,paper);
    s.box(0,y+13,Math.max(1,w*value/full),13,colour);
  }
});
function runTarget(t,col,hold){
  target=t;
  site=col;
  pinned=hold;
  cropped=calculate(t,true,col);
  result=method==='crop'?cropped:calculate(t,false,col);
  choose('depths',depth);
  choose('method',method);
  $('release').disabled=!pinned;
  $('targetReading').textContent=`${hold?'Held':'Target'} · tick ${t}, site ${col} · ${result.bit?'black':'white'} · ${fmt(result.updates)} cell updates`;
  drawCone();
  drawBars();
  const centre=t+2*Math.floor(t*t/4);
  const message=!col?'This is the prize column.':Math.abs(col)===t?'On the edge only one cell per tick can influence the answer.':'Moving away from the centre narrows the region.';
  readout('cost',`${col?'Site '+col:'Centre'} · Tick ${t}`,message,
    `The target region takes <strong>${fmt(cropped.updates)}</strong> updates. At the same tick the centre takes ${fmt(centre)}, and either outer edge takes ${t}.`);
}
for(const b of $('depths').children) b.onclick=()=>{depth=Number(b.value);runTarget(depth,0,false);};
for(const b of $('method').children) b.onclick=()=>{method=b.value;runTarget(target,site,pinned);};
for(const b of $('positions').children) b.onclick=()=>{
  if(b.id==='release')return runTarget(target,site,false);
  runTarget(target,{west:-target,middle:0,half:Math.ceil(target/2),east:target}[b.value],true);
};
runTarget(depth,0,false);

const centreBits = new Uint8Array(2**14);
walkSeed(centreBits.length-1, (t,row) => { centreBits[t] = Number((row >> BigInt(t)) & 1n); });
const pairsByLength=sequence(12,i=>{
  const k=i+2, pairs=[];
  for(let n=2**(k-1);n<2**k;n++) if(centreBits[n]!==centreBits[n+2**k]) pairs.push([n,n+2**k]);
  $('digits').add(new Option(`${k} digits · ${fmt(pairs.length)} pairs`,k));
  return pairs;
});
$('digits').value=8;
let pairIndex=0;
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
  inspect(canvas,u=>Math.round((u-x(0))/pitch)+1,setRead,()=>step,1,digits+1);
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
  const options=pairsByLength[digits-2];
  pair=options[pairIndex];
  $('other').disabled=options.length===1;
  $('tally').textContent=`Pair ${fmt(pairIndex+1)} of ${fmt(options.length)} with opposite answers.`;
  setRead(1,digits+1,1);
}
$('digits').onchange=()=>{pairIndex=0; resetTape();};
$('other').onclick=()=>{pairIndex=(pairIndex+1)%pairsByLength[digits-2].length;resetTape();};
$('last').onclick = () => setRead(digits+1);
resetTape();
