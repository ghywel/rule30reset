'use strict';

// A pair stores the right and middle parent. Its successor stores middle and left.
function advance(pair, bit) {
  return ((pair & 1) << 1) | (bit ^ Number(pair !== 0));
}
const pairName = n => n.toString(2).padStart(2,'0');
let extra = 1, word, paths, step;
function drawPairs(canvas,w) {
  if (!paths) return;
  const compact = w<490;
  const s=surface(canvas,compact ? 282 : 350);
  const {ctx} = s;
  const gap = (w-44)/word.length;
  const x = j => 22+j*gap, y = pair => 95+pair*(compact ? 53 : 70);
  const nodeWidth = Math.min(37, gap-4);
  const colours = [blue,'#9541b6',coral,'#286981'];
  const bitSize=Math.min(28,gap-4);
  s.label('Start',x(0),13,'center',muted,true);
  const reset=resets(word.slice(0,-1))[0];
  if(reset) s.box(x(reset[0]+1)-bitSize/2-2,28,(reset[1]-reset[0])*gap+bitSize+4,bitSize+6,gold);
  s.box(x(word.length)-bitSize/2-3,28,bitSize+6,bitSize+6,sky);
  s.label('Read →',x(1)+(word.length-2)*gap/2,13,'center',ink,true);
  s.label('+1',x(word.length),13,'center',blue,true);
  if(step>0) s.box(x(step)-nodeWidth/2-2,66,nodeWidth+4,s.height-70,'#edf3ff');
  word.forEach((bit,i)=>{
    const px=x(i+1);
    if(!bit) s.outline(px-bitSize/2,31,bitSize,bitSize,'#9aaab5',1);
    s.box(px-bitSize/2,31,bitSize,bitSize,bit?ink:'white');
    s.label(bit,px,31+bitSize/2,'center',bit?'white':ink,true);
  });
  for(let j=0;j<paths.length-1;j++) {
    const singles=paths[j].length===1;
    ctx.globalAlpha=j<step ? 1 : .14;
    for (const p of paths[j]){
      const next=advance(p,word[j]);
      ctx.beginPath();
      ctx.moveTo(x(j),y(p));
      const mid=x(j)+gap/2;
      ctx.bezierCurveTo(mid,y(p),mid,y(next),x(j+1),y(next));
      ctx.lineWidth=singles?3:2;
      ctx.strokeStyle=singles?mint:colours[p];
      ctx.stroke();
    }
  }
  paths.forEach((pairs,j)=>{
    ctx.globalAlpha=j<=step ? 1 : .21;
    for(const p of pairs) {
      const colour=pairs.length===1?mint:colours[p];
      s.box(x(j)-nodeWidth/2,y(p)-12,nodeWidth,24,colour);
      s.label(pairName(p),x(j),y(p),'center','white',true);
      if (j===step) s.outline(x(j)-nodeWidth/2-2,y(p)-14,nodeWidth+4,28,ink,1.3);
    }
  });
  ctx.globalAlpha=1;
  canvas.classList.add('pick');
  inspect(canvas,u=>Math.round((u-22)/gap),setStep,()=>step,0,word.length);
}
const paintPairs=watch('pairs',drawPairs);
const setStep=player('steps','Step',j=>{
  step=j;
  paintPairs();
  const states=paths[j], agree=states.length===1;
  let message='The scan starts with every possible right and middle parent.';
  if(j) message=`After reading <b>${word.slice(0,j).join('')}</b>, ${agree?'the pair is':'the possible pairs are'} ${states.map(pairName).join(', ')}.`;
  if (agree) message+=` All four guesses first agree at step ${paths.findIndex(states=>states.length===1)}. They stay together from then on.`;
  else if(j===word.length-1) message+=' Read the extra cell next.';
  else if(j===word.length) message+=' These inputs leave different possible pasts. Try flipping a bit.';
  readout('pairStatus',agree?'Four paths, one pair':states.length+' possible pairs',message);
},650);
function resetWord(z,edit=false) {
  extra=z;
  choose('extra',z);
  if(!edit) word=[0,...Array(Number($('run').value)).fill(1),0,z];
  word[word.length-1]=z;
  const group=$('word');
  if(group.children.length!==word.length){
    group.replaceChildren();
    word.forEach((_,i)=>{
      const b=document.createElement('button');
      b.setAttribute('aria-label','Black at scan step '+(i+1));
      b.onclick=()=>{
        word[i]^=1;
        if(i<word.length-1) $('run').value='edit';
        resetWord(word.at(-1),true);
      };
      group.append(b);
    });
  }
  word.forEach((v,i)=>{
    group.children[i].textContent=v;
    group.children[i].setAttribute('aria-pressed',!!v);
  });
  paths=[[0,1,2,3]];
  for (const bit of word) paths.push([...new Set(paths.at(-1).map(p=>advance(p,bit)))]);
  setStep(word.length,word.length,0);
}
$('run').onchange=()=>resetWord(extra);
for(const b of $('extra').children) b.onclick=()=>resetWord(Number(b.value),true);
$('before').onclick=()=>setStep(word.length-1);
$('after').onclick=()=>setStep(word.length);
resetWord(1);

// Return both delimiting whites. Consecutive runs may share an endpoint.
function resets(row) {
  let last=-1;
  const hits=[];
  row.forEach((bit,i)=>{
    if(bit) return;
    if(last>=0 && (i-last-1)%3===1) hits.push([last,i]);
    last=i;
  });
  return hits;
}

// At a white divider the first child toggles on every black source tick.
// A nonwhite driver then fixes a starting point for the next periodic wheel.
function excursion(source,limit) {
  const q=source.length*2;
  let v=0;
  const first=sequence(q,t=>{
    const current=v;
    v^=source[t%source.length];
    return current;
  });
  const wheels=[Array(q).fill(0),first];
  let returned=false;
  while(!returned && wheels.length<=limit){
    const a=wheels.at(-2), b=wheels.at(-1);
    const anchor=b.indexOf(1);
    const c=Array(q).fill(0);
    for(let i=0;i<q;i++){
      const t=(anchor+i)%q;
      c[(t+1)%q]=rule(a[t],b[t],c[t]);
    }
    wheels.push(c);
    returned=c.every(bit=>!bit);
  }
  return {wheels,q,returned};
}

const examples={
  small: {word:'1',limit:6,origin:2},
  medium:{word:'01',limit:24,origin:7},
  deep:{word:'1101',limit:400,origin:28},
  late:{word:sequence(64,i=>[0,4,19,41,59].includes(i)?1:0).join(''),limit:112,origin:0},
  miss:{word:'00001',limit:30,origin:0}
};
let data,phase;
function loadExcursion(){
  const name=$('source').value;
  const {word,limit,origin}=examples[name];
  const p=word.length;
  const first=excursion([...word].map(Number),limit);
  const end=first.wheels.length-1;
  const control=name==='miss';
  const second=control?excursion(first.wheels[end-1],40):null;
  const period=second?second.q:first.q;
  const rows=sequence(period,t=>{
    const bits=first.wheels.map(col=>col[t%first.q]);
    if(second) bits.push(...second.wheels.slice(1).map(col=>col[t]));
    return bits;
  });
  const hits=rows.map(row=>resets(row)[0]);
  const latest=hits.reduce((best,hit,t)=>hit[1]>hits[best][1]?t:best,0);
  data={name,p,word,first,period,rows,hits,latest,origin,end,control};
  $('miss').hidden=!control;
  const range = control?'This period-five comparison is outside the power-of-two case. It shows why the next interval could matter.':
    name==='late'?'This test source is constructed. Its 5 black ticks are at phases 0, 4, 19, 41 and 59.':
    'This is a settled stretch of the single seed. Phase 0 here occurs at tick 8,162.';
  $('clockInfo').innerHTML=`<strong>${p} → ${2*p} ticks.</strong> ${range}`;
  $('clockCaption').textContent=control?
    'The white wheels are at 0 and 23. The first interval repeats every 10 ticks. The next repeats every 20. Its first 40 wheels are shown.':
    `Wheels increase to the right. The source is immediately left of wheel ${origin}. ${first.returned ? 'The next white wheel is '+(origin+end)+'.' : 'No white return through wheel '+end+'.'} Each highlighted run encloses 1, 4, 7, … black cells between whites.`;
  setPhase(control?1:latest,period-1,0);
}
const paintDelays=watch('delays',(canvas,w)=>{
  if(!data) return;
  const {period,hits,latest,control,end}=data;
  const peak=hits[latest][1], dx=(w-52)/period;
  const s=surface(canvas,188), y=b=>149-b/peak*117;
  s.label('Wheels from divider',0,11,'left');
  for(const b of [0,Math.floor(peak/2),peak]){
    s.label(b,31,y(b),'right');
    s.path([[39,y(b)],[w-12,y(b)]],'#d5dfe3',1);
  }
  hits.forEach(([,b],i)=>{
    const x=39+i*dx, h=149-y(b);
    s.box(x,y(b),dx-(dx>4?1:0),h,i===phase?coral:blue);
    if((i===0 || i===period-1 || i===phase) && (i===phase || Math.abs(i-phase)*dx>24))
      s.label(i,x+dx/2,163,'center',i===phase?coral:ink,true);
  });
  if(control) s.path([[39,y(end)],[w-12,y(end)]],mint,2,[4,3]);
  s.label('Phase',w/2,181);
  inspect(canvas,x=>Math.floor((x-39)/dx),setPhase,()=>phase,0,period-1);
  $('delayGuide').textContent=`Hover or tap any bar. Phase ${phase} (orange) needs ${hits[phase][1]} wheels. `+
    (control ? 'Bars above the green line cross the next white divider before a reset.' :
    `${hits.filter(([,b])=>b<=7).length} of ${period} phases find a reset within seven wheels. The longest wait is ${peak}.`);
});
const paintCycle=watch('cycle',(canvas,w)=>{
  if(!data) return;
  const {p,word,first}=data;
  const bits=first.wheels[1];
  const s=surface(canvas,113);
  const dx=Math.min(46,(w-95)/p);
  const start=91+(w-95-p*dx)/2;
  const offset=phase%p;
  const base=Math.floor(phase/(2*p))*2*p;
  inspect(canvas,(u,v)=>{
    const column=Math.floor((u-start)/dx);
    if(column<0||column>=p) return -1;
    return base+column+(v>=76?p:0);
  },setPhase,()=>phase,0,data.period-1);
  const rows=[[...word].map(Number),bits.slice(0,p),bits.slice(p)];
  rows.forEach((row,i)=>{
    const y=4+i*38;
    s.label(['Source','1st half','2nd half'][i],start-10,y+14,'right',muted,true);
    row.forEach((bit,j)=>{
      const x=start+j*dx;
      s.box(x,y,dx-(dx>9?1:0),28,bit?ink:paper);
      if(dx>=15) s.label(bit,x+dx/2,y+14,'center',bit?'white':ink,true);
      if(j===offset && i>0) {
        const active=(phase%(2*p)<p)===(i===1);
        s.outline(x-1,y-1,dx+1,30,active?coral:blue,2);
      }
    });
  });
});
function drawClock(canvas,w) {
  if (!data) return;
  const {period,rows,hits,origin,end,control,first}=data;
  const axis=44;
  const count=rows[0].length;
  const maxCols=Math.max(20,Math.floor((w-axis-14)/6));
  const windowWidth=Math.min(count,maxCols);
  const maxStart=count-windowWidth;
  $('scroll').hidden=maxStart===0;
  panJump=Math.max(1,windowWidth-3);
  const [open,close]=hits[phase];
  if(!manualPan) pan=close-Math.floor(windowWidth*.76);
  const offset=pan=clamp(pan,0,maxStart);
  $('left').disabled=offset===0;
  $('right').disabled=offset===maxStart;
  const nRows=period===20?20:Math.min(16,period);
  const start=Math.floor(phase/nRows)*nRows;
  const dx=Math.min(34,(w-axis-14)/windowWidth),dy=Math.min(36,Math.max(16,320/nRows));
  const left=axis+(w-axis-14-windowWidth*dx)/2, top=46;
  const s=surface(canvas,top+dy*nRows+30);
  const x=j=>left+(j-offset)*dx;
  const y=t=>top+(t-start)*dy;
  s.label('Phase',left-6,12,'right');
  const step=dx>27 ? 1 : dx>14 ? 3 : 6;
  const last=offset+windowWidth-1;
  for(let j=offset;j<=last;j++){
    if (((j-offset)%step===0 && last-j>=step) || j===last)
      s.label(j+origin,x(j)+dx/2,26);
    s.box(x(j)+dx/2,top-6,1,4,'#93a3ab');
  }
  for(let t=start;t<start+nRows;t++){
    s.label(t,left-7,y(t)+dy/2,'right',t===phase?coral:muted,t===phase);
    const [a,b]=hits[t];
    for(let j=offset;j<=last;j++){
      const divider=j===0 || (j===end && first.returned);
      let colour=divider?sky:rows[t][j]?ink:paper;
      if(j>a && j<b) colour=gold;
      s.box(x(j),y(t),dx-(dx>9?1:0),dy-1,colour);
      if(dx>=17 && dy>=16) s.label(rows[t][j],x(j)+dx/2,y(t)+dy/2,'center',colour===ink?'white':ink);
    }
  }
  s.outline(left-1,y(phase)-1,windowWidth*dx+1,dy+1,coral,2);
  if(open>=offset && close<=last) s.outline(x(open),y(phase),(close-open+1)*dx,dy-1,coral,2.5);
  const location = close>last ? 'Reset →' : open<offset ? '← Reset' : period+' phases';
  s.label(`Wheels ${origin+offset}–${origin+last} · ${location}`,left+windowWidth*dx/2,s.height-12);
  pickRows(canvas,top,dy,nRows,i=>setPhase(start+i),()=>phase-start);
}
let manualPan=false,pan=0,panJump;
const paintClock=watch('clock',drawClock);
// Pair the two halves within the same doubled cycle, including the period-five control.
function oppositePhase(t) {
  return t%(2*data.p)<data.p ? t+data.p : t-data.p;
}
function comparePhases(t) {
  const {rows,period,origin,word,p}=data;
  const other=oppositePhase(t);
  const describe=i=>{
    const before=rows[(i+period-1)%period][1];
    const group=rows[i].slice(1,4).join('');
    const rise=!before && rows[i][1];
    return `Phase ${i} · ${before}→${group[0]}${rise?' <b>correction</b>':''} · ${group==='010'?'<b>010 reset</b>':group}`;
  };
  const active=word[(t+p-1)%p]==='1';
  $('twins').innerHTML=`<b>Wheels ${origin+1}–${origin+3}</b><br>${describe(t)}<br>${describe(other)}<br>`+
    (active?'The source was black one tick ago. Exactly one of these phases gets 010 here.':
      'The source was white one tick ago. Neither phase gets 010 here.');
  // The two-interval control also has misses. Stay on this very phase.
  const {control,hits,end}=data;
  $('transfer').hidden=!control || hits[t][1]<=end;
  if($('transfer').hidden) return;
  const before=rows[(t+period-1)%period];
  const rise=j=>Number(!before[j] && rows[t][j]);
  const runs=rows[t].slice(0,end+1).join('').split('0').map(s=>s.length).filter(n=>n%3===2);
  const total=rise(1)+runs.length+rise(end+1);
  $('transfer').innerHTML=`<b>Stay on phase ${t}. The first interval missed.</b><br>
    Corrections just after the two dividers · ${rise(1)} and ${rise(end+1)}<br>
    Runs of length 2, 5, 8, … in the missed interval · ${runs.length}<br>
    Total ${total} is ${total%2?'odd, predicting 010':'even, excluding 010'} at wheels ${end+1}–${end+3}.
    The row reads <b>${rows[t].slice(end+1,end+4).join('')}</b>. This tests just those three cells.`;
}
const setPhase=player('phases','Phase',t=>{
  phase=t;
  const {hits,origin,first,control,p,end}=data;
  const [a,b]=hits[phase];
  manualPan=false;
  paintDelays();
  paintCycle();
  paintClock();
  comparePhases(t);
  const explain=control && b>end ?
    `The first stretch ends at wheel 23 without a reset on phase ${t%10}. The same tick is caught ${b-end} wheels into the next stretch.` :
    `On this tick the first reset spans wheels ${a+origin}–${b+origin}. It contains ${b-a-1} black ${b-a===2?'cell':'cells'}.`;
  const v=first.wheels[1][t%(2*p)];
  readout('catch',`Caught at wheel ${b+origin}`,explain,
    `The first wheel after the divider reads <b>${v}</b> now (orange) and <b>${1-v}</b> after ${p} ${p===1?'tick':'ticks'} (blue).`);
},550);
$('left').onclick=()=>{manualPan=true; pan-=panJump; paintClock();};
$('right').onclick=()=>{manualPan=true; pan+=panJump; paintClock();};
$('early').onclick=()=>setPhase(data.hits.reduce((best,h,t)=>h[1]<data.hits[best][1]?t:best,0));
$('source').onchange=loadExcursion;
$('late').onclick=()=>setPhase(data.latest);
$('miss').onclick=()=>{
  const {hits,end,period}=data;
  for(let j=1;j<=period;j++){
    const i=(phase+j)%period;
    if(hits[i][1]>end) return setPhase(i);
  }
};
$('opposite').onclick=()=>setPhase(oppositePhase(phase));
$('showRise').onclick=()=>{
  const {period,rows}=data;
  for(let j=1;j<=period;j++){
    const i=(phase+j)%period;
    if(!rows[(i+period-1)%period][1] && rows[i][1]) return setPhase(i);
  }
};
if(location.hash==='#transfer') $('source').value='miss';
loadExcursion();

// The first 128 wheels are autonomous. Use actual earlier phases of the seed.
const edge=[Uint8Array.from({length:128},(_,j)=>Number(j===0))];
for(let t=1;t<=519;t++) {
  const prev=edge[t-1];
  edge.push(prev.map((v,j)=>rule(prev[j-2]||0,prev[j-1]||0,v)));
}
// Once the extra symbol has been read, every initial pair gives the same
// result. The first bit of the new pair at step j is previous wheel j-1.
function recover(bits, extraIndex, pair=0) {
  const prefix = new Uint8Array(extraIndex);
  for (let j=bits.length-1; j>=1; j--) {
    pair = advance(pair,bits[j]);
    if (j<=extraIndex) prefix[j-1] = pair >> 1;
  }
  return prefix;
}
function schedule(width,age,k) {
  const layers=[];
  let bits=edge[age].slice(0,width);
  for(let i=0;i<k;i++){
    const hit=resets(bits).filter(([a])=>a>0).at(-1);
    layers.push({bits,hit});
    if(!hit) break;
    bits=recover(bits,hit[0]-1);
  }
  return layers;
}
const startingTicks=sequence(8,i=>{
  const b=document.createElement('button');
  b.onclick=()=>{ $('age').value=512+i; paintLayers(); };
  $('starts').append(b);
  return b;
});
function drawLayers(canvas,w){
  const k=Number($('target').value);
  const width=Number($('band').value),age=Number($('age').value);
  choose('presets',width);
  $('enough').textContent='Find a width for all eight ticks';
  const scans=startingTicks.map((b,i)=>{
    const t=512+i, layers=schedule(width,t,k);
    const done=layers.filter(row=>row.hit).length;
    b.setAttribute('aria-label',`Tick ${t}, ${done} of ${k} scans succeeded`);
    b.setAttribute('aria-pressed',t===age);
    b.classList.toggle('short',done<k);
    b.innerHTML=`${t}<strong>${done}/${k}</strong>`;
    return {layers,done};
  });
  const {layers,done}=scans[age-512];
  const dx=Math.min(23,(w-66)/width),dy=Math.min(41,330/k);
  const s=surface(canvas,60+dy*k);
  s.label('Tick',0,14,'left');
  s.label('Edge',44,14,'left');
  s.label('← scan',44+width*dx,14,'right');
  for(let i=0;i<k;i++){
    const y=34+i*dy, layer=layers[i];
    s.label(age-i,31,y+dy*.36,'right');
    s.box(44,y,width*dx,dy*.7,'#f1f3f5');
    if(!layer) continue;
    const [a,b]=layer.hit||[-1,-1];
    layer.bits.forEach((v,j)=>{
      const colour=j===a-1?blue:j>=a && j<=b?gold:v?ink:paper;
      s.box(44+j*dx,y,dx-(dx>6?1:0),dy*.7,colour);
      if(dx>15) s.label(v,44+(j+.5)*dx,y+dy*.35,'center',colour===ink||colour===blue?'white':ink);
    });
    if(layer.hit){
      s.box(44,y+dy*.7,dx*(a-1),dy*.22,'#d6f4e9');
      s.path([[44,y+dy*.82],[44+dx*(a-1),y+dy*.82]],mint,2);
    } else {
      s.outline(44,y,Math.max(1,dx*layer.bits.length),dy*.7,coral);
    }
    s.label(layer.hit?'✓':'✕',w-10,y+dy*.35,'center',layer.hit?mint:coral,true);
  }
  const detail=done===k?'All requested scans closed for this starting tick.':
    `Scan ${done+1} has no complete reset with an extra cell in its remaining strip. A wider view can supply another chance.`;
  readout('capacity',`${done} of ${k} ${k===1?'step':'steps'} secured`,detail,
    'Available cells per scan<br><b>'+layers.map(l=>l.bits.length).join(' → ')+'</b>',
    `This width works for ${scans.filter(v=>v.done===k).length} of the 8 starting ticks shown.`);
}
const paintLayers=watch('layers',drawLayers);
for(const id of ['target','band']) $(id).onchange=()=>{
  const field=$(id);
  field.value=clamp(Math.round(Number(field.value)),Number(field.min),Number(field.max));
  paintLayers();
};
for(const button of $('presets').children) button.onclick=()=>{$('band').value=button.value;paintLayers();};
$('enough').onclick=()=>{
  const k=Number($('target').value);
  for(let w=8;w<=128;w++){
    if(startingTicks.every((_,i)=>schedule(w,512+i,k).every(v=>v.hit))){
      $('band').value=w;
      paintLayers();
      $('enough').textContent=`All eight work at width ${w}`;
      return;
    }
  }
  $('band').value=128;
  paintLayers();
  $('enough').textContent='No common width up to 128';
};
