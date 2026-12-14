'use strict';

// Index 0 stays white, depth 1 is immediately to its left.
function wallRows(start, depth, ticks) {
  const length = depth + ticks + 2;
  const rows = [Uint8Array.from({ length }, (_,d) => d > 0 && start(d) ? 1 : 0)];
  for (let t=1; t<=ticks; t++) {
    const prev = rows[t-1], row = new Uint8Array(length);
    for (let d=1; d<length-t; d++) row[d] = rule(prev[d+1],prev[d],prev[d-1]);
    rows.push(row);
  }
  return rows;
}

const bitName = bit=>bit?'black':'white';
let paired=true, active, tick=0, catalogue, cases, cutRuns, cutTime, bucket, cutSize;
const fromNumber=n=>d=>d<=24 && ((n >>> (d-1))&1);
const seven = d=>d===3 || d===5 || d%7===2;
const stripe = d=>d===1 || d%2===0;
function fails(t,bit,earlier) {
  if(!paired) return !(t%2) && !bit;
  if(t===0) return !!bit;
  return t%2 ? !bit : !bit && !earlier;
}

function example(title,start,width,missing=null) {
  const end = width===Infinity ? 112 : Math.max(20,width+20,missing===null?0:missing+15);
  const depth = width===Infinity ? 96 : Math.max(24,width+6,missing||0);
  const rows=wallRows(start,depth,end);
  const trace=rows.map(r=>r[1]);
  const fail=trace.findIndex((bit,t)=>fails(t,bit,trace[t-2]));
  return {title,start,width,rows,trace,fail,depth,missing};
}
function finite(title,n) {
  return example(title,fromNumber(n),32-Math.clz32(n));
}
function pattern(n) {
  const width=paired?2+7*(n-1):n;
  return example(paired?`Cut after ${n} spikes`:`Stripe cut at ${n}`,
    d=>d<=width && (paired ? seven(d) : stripe(d)),width,width+(paired?7:2));
}
function reference() {
  return example(paired?'Endless spikes':'Endless stripe',paired?seven:stripe,Infinity);
}

// Exact for the first 32 ticks because only the first 32 depths can then
// matter. The exceptional survivors are continued with a padded array.
function firstFailure(n) {
  let row=n, earlier=0;
  for(let t=0;t<32;t++) {
    const bit=row&1;
    if(fails(t,bit,earlier)) return t;
    if(!(t%2)) earlier=bit;
    row=(row>>>1)^(row|(row<<1));
  }
  const trace=wallRows(fromNumber(n),1,64).map(r=>r[1]);
  return trace.findIndex((v,t)=>fails(t,v,trace[t-2]));
}

const cache=new Map();
function census() {
  if (cache.has(paired)) return cache.get(paired);
  let early=0,after=0,last=0,total=0;
  const rows=sequence(24,i=>{
    const size=2**i, counts=[], witness=[];
    for (let n=size; n<2*size; n++) {
      const t=firstFailure(n);
      if(t<0) throw new Error('Extend the wall census horizon');
      if(!counts[t]) {counts[t]=0; witness[t]=n;}
      counts[t]++;
      if(t<=2) early++;
      if(t>i) after++;
    }
    total+=size;
    last=Math.max(last,counts.length-1);
    return {counts,witness,size};
  });
  const value={rows,total,early,after,last};
  cache.set(paired,value);
  return value;
}

function preview(run,ctx) {
  const {rows,depth,fail}=run;
  const tall=depth>30;
  const n=tall ? depth : 24;
  const height=tall?Math.min(100,rows.length):10;
  const dx=292/n,dy=100/height;
  ctx.fillStyle='#f1f3f4';
  ctx.fillRect(0,0,320,100);
  for(let t=0;t<height;t++){
    ctx.fillStyle=ink;
    for(let d=1;d<=n;d++) if(rows[t][d]) ctx.fillRect((n-d)*dx,t*dy,dx-(tall?0:1),dy-(tall?0:1));
    ctx.fillStyle=t===fail?coral:t>fail&&fail>=0?'#ccd6db':mint;
    ctx.fillRect(302,t*dy,16,Math.max(1,dy-1));
  }
  if(tall && fail>=0) {
    ctx.fillStyle=coral;
    ctx.fillRect(0,fail*dy,320,4);
  }
}
function why(r) {
  const t=r.fail;
  if (t<0) return 'The reference continues indefinitely to the left. It passes every check shown.';
  if (!paired) return `The watched cell is white at tick ${t}. Every even tick must be black.`;
  if (!t) return 'The watched cell starts black. This test requires white at tick 0.';
  if (t%2) return `Tick ${t} is odd. The watched cell should be black, but it is white.`;
  return `Ticks ${t-2} and ${t} are both white. These are consecutive even readings. The black cell in between does not save the row.`;
}
function describe(r) {
  if(r.width===Infinity) return 'The pattern has no last black cell.';
  if(!r.width) return 'There are no black cells in the starting row.';
  const arrival=r.width-1;
  if (r.missing) return `The first missing black at depth ${r.missing} can first change the reading at tick ${r.missing-1}.`;
  return `The last black at depth ${r.width} can first affect the test at tick ${arrival}.` +
    (r.fail>arrival ? ` The row survives into the white tail for ${r.fail-arrival} more ticks.` :
     r.fail<arrival ? ' The row has already failed by then.' : ' It fails right then.');
}

function show(run) {
  active=run;
  choose('examples',cases.indexOf(run));
  $('runName').textContent=run.title;
  const {width,fail,trace}=run;
  $('first').disabled=!width || width===Infinity;
  $('failure').disabled=fail<0;
  readout('finding',fail<0?'All '+trace.length+' ticks pass':'First failure at tick '+fail,why(run),describe(run));
  cells.forEach((b,i)=>{
    const v=Number(run.start(20-i));
    b.setAttribute('aria-pressed',String(!!v));
    b.title=`Depth ${20-i} · ${bitName(v)}`;
  });
  $('editHint').textContent=width>20?'An edit copies the nearest 20 cells and cuts off the rest.':'Cell 1 is next to the wall.';
  setTick(fail<0?trace.length-1:fail,trace.length-1,0);
}

const drawWall=watch('stripes',(canvas,w)=>{
  if(!active) return;
  const {depth,rows,width,fail}=active;
  const compact=w<470, left=compact?31:42, right=compact?49:86;
  const top=44, dx=(w-left-right)/depth;
  const dy=Math.min(18,488/rows.length);
  const x=d=>left+(depth-d)*dx;
  const y=t=>top+t*dy;
  const s=surface(canvas,top+rows.length*dy+10);
  const gap=dx>8&&dy>8?1:0;
  const wall=x(0)+3, check=w-(compact?11:24);
  s.label('Tick',0,14,'left');
  s.label('Depth '+depth,left,14,'left');
  s.label('1',x(1)+dx/2,30,'center',ink,true);
  s.label('Wall',wall+6,14,'center',blue,true);
  s.label(compact?'✓':'Test',check,30,'center',mint,true);
  for(let d=5;d<depth;d+=5) if (dx*5>22 || d%15===0) s.label(d,x(d)+dx/2,30);
  const markEvery=dy<8?5:dy<14?2:1;
  const pairFail=paired && fail>0 && !(fail%2);
  rows.forEach((row,t)=>{
    const late=fail>=0 && t>fail;
    if (t===tick || t===fail || (!(t%markEvery) && Math.abs(t-tick)*dy>12 && (fail<0||Math.abs(t-fail)*dy>12))) {
      if (t!==fail || t===tick || Math.abs(t-tick)*dy>12)
        s.label(t,left-7,y(t)+dy/2,'right',t===fail?coral:t===tick?blue:muted,t===fail||t===tick);
    }
    for(let d=1;d<=depth;d++){
      const colour=row[d]?(late?'#bbc7cf':ink):(late?'#f5f6f7':paper);
      s.box(x(d),y(t),dx-gap,dy-gap,colour);
    }
    s.box(wall,y(t),compact?10:15,dy,sky);
    const free=!paired && t%2;
    if (!late) {
      const col=fail===t?coral:free?'#b5bec9':mint;
      if (dy>=12) s.label(t===fail?'✕':free?'·':'✓',check,y(t)+dy/2,'center',col,true);
      else s.box(check-5,y(t),10,dy-1,col);
    }
  });
  if (width && width!==Infinity) {
    s.path([[x(width)+dx/2,top+dy/2],[x(1)+dx/2,y(width-1)+dy/2]],'#fff',3);
    s.path([[x(width)+dx/2,top+dy/2],[x(1)+dx/2,y(width-1)+dy/2]],blue,2,[5,3]);
  }
  s.outline(x(1)-1,top,dx+1,rows.length*dy,gold,2);
  s.outline(left,y(tick),wall-left+12,dy,blue,1.6);
  if(fail>=0){
    for(const t of pairFail?[fail-2,fail]:[fail]){
      s.outline(x(1)-2,y(t)-1,dx+3,dy+2,coral,2.2);
      s.path([[wall+13,y(t)+dy/2],[check-7,y(t)+dy/2]],coral,2);
    }
  }
  pickRows(canvas,top,dy,rows.length,setTick,()=>tick);
});
const setTick=player('time','Tick',t=>{
  tick=t;
  const {trace,fail}=active;
  let note=t===fail?'First failure.':fail>=0 && t>fail?'Already failed at tick '+fail+'.':
    !paired ? t%2?'Free tick. Either colour is allowed.':'Even tick. Black passes.' :
    t===0?'The first cell must be white.':t%2?'Odd tick. Black passes.':
    `The previous even reading was ${bitName(trace[t-2])}. This pair passes.`;
  $('inspect').textContent=`Tick ${t}  ·  Watched cell is ${bitName(trace[t])}. ${note}`;
  drawWall();
},235);
function editable() {
  let n=0;
  for(let i=1;i<=20;i++) if(active.start(i)) n+=2**(i-1);
  return n;
}
const cells=sequence(20,i=>{
  const b=document.createElement('button');
  b.setAttribute('aria-label','Black at depth '+(20-i));
  b.textContent=20-i;
  b.onclick=()=>show(finite('Your row',editable()^(1<<(19-i))));
  $('editor').append(b);
  return b;
});
$('clear').onclick=()=>show(finite('All white',0));
$('random').onclick=()=>show(finite('Random width 20',2**19+Math.floor(Math.random()*2**19)));
$('mutate').onclick=()=>show(finite('One cell flipped',editable()^(1<<Math.floor(Math.random()*20))));
$('first').onclick=()=>setTick(active.width-1);
$('failure').onclick=()=>setTick(active.fail);

function openBucket() {
  const [i,t]=bucket;
  const n=catalogue.rows[i].witness[t];
  if(!n) return;
  show(finite(`Width ${i+1} · census example`,n));
  $('experiment').scrollIntoView({block:'start'});
}
$('openBucket').onclick=openBucket;
const drawCensus=watch('census',(canvas,w)=>{
  if(!catalogue) return;
  const {rows,last}=catalogue;
  const left=36,top=44,dy=17,dx=(w-left-10)/(last+1);
  const s=surface(canvas,top+24*dy+10);
  const x=t=>left+dx*t, y=i=>top+dy*i;
  s.label('Width',0,12,'left');
  s.label('Tick of first failure →',w-5,12,'right');
  for(let t=0;t<=last;t+=dx>19?2:5) s.label(t,x(t)+dx/2,30);
  rows.forEach(({size,counts},i)=>{
    s.label(i+1,left-8,y(i)+dy/2,'right');
    s.box(left,y(i),dx*(last+1),dy-1,paper);
    counts.forEach((n,t)=>{
      const share=n/size;
      const light=clamp(84+4*Math.log2(1/share)-68,22,78);
      const colour=t===counts.length-1?coral:`hsl(214 58% ${light}%)`;
      s.box(x(t),y(i),dx-1,dy-1,colour);
    });
  });
  const line=rows.map((_,i)=>[x(i)+dx/2,y(i)+dy/2]);
  s.path(line,'white',4);
  s.path(line,mint,2);
  const [i,t]=bucket, {counts,size}=rows[i], n=counts[t]||0;
  s.outline(x(t),y(i),dx-1,dy-1,ink,2);
  $('bucket').textContent=`Width ${i+1} · tick ${t}  —  ${fmt(n)} of ${fmt(size)} rows first fail here. `+
    (n?(t>i?'The white tail has reached the watched cell.':t===i?'The last black first reaches the test.':'The last black has yet to arrive.'):'Choose a coloured square.');
  $('openBucket').disabled=!n;
  const at=e=>{
    const r=canvas.getBoundingClientRect();
    const i=Math.floor((e.clientY-r.top-top)/dy), t=Math.floor((e.clientX-r.left-left)/dx);
    if(i<0||i>23||t<0||t>last) return false;
    if(bucket[0]!==i||bucket[1]!==t){bucket=[i,t]; drawCensus();}
    return true;
  };
  canvas.tabIndex=0;
  canvas.classList.add('pick');
  canvas.onpointermove=e=>{if(e.pointerType==='mouse')at(e);};
  canvas.onclick=e=>{if(at(e))openBucket();};
  canvas.onkeydown=e=>{
    if(e.key==='Enter')return openBucket();
    const delta={ArrowLeft:[0,-1],ArrowRight:[0,1],ArrowUp:[-1,0],ArrowDown:[1,0]}[e.key];
    if(!delta) return;
    e.preventDefault();
    bucket=[clamp(i+delta[0],0,23),clamp(t+delta[1],0,last)];
    drawCensus();
  };
});
const drawCuts=watch('cuts',(canvas,w)=>{
  if(!cutRuns) return;
  const a=cutRuns[1].missing-5,b=Math.max(...cutRuns.slice(1).map(r=>r.fail))+3;
  const pitch=(w-24)/(b-a+1);
  const x=t=>12+(t-a)*pitch;
  const s=surface(canvas,240);
  for(let i=a;i<=b;i++) if((i-a)%Math.ceil(29/pitch)===0) s.label(i,x(i)+pitch/2,12);
  cutRuns.forEach((r,i)=>{
    const y=49+69*i;
    s.label(r.title,5,y-14,'left',ink,true);
    s.label(r.fail<0?'Passes':'Fails at '+r.fail,w-4,y-14,'right',r.fail<0?mint:coral,true);
    for(let t=a;t<=b;t++) {
      s.box(x(t),y,pitch-1,28,r.trace[t]?ink:paper);
      if(t===r.fail) s.outline(x(t)-1,y-1,pitch+1,30,coral,3);
    }
    if (r.missing) s.box(x(r.missing-1)-2,y-6,3,42,blue);
  });
  s.outline(x(cutTime),47,pitch-1,171,'#bc8300',2);
  $('cutNote').textContent=`Tick ${cutTime} · From top to bottom, ${cutRuns.map(r=>bitName(r.trace[cutTime])).join(', ')}.`;
  inspect(canvas,u=>a+Math.floor((u-12)/pitch),t=>{cutTime=t;drawCuts();},()=>cutTime,a,b);
});
function compareCuts(n) {
  cutSize=n;
  cutRuns=[reference(),pattern(n),pattern(n+(paired?1:2))];
  cutTime=cutRuns[1].missing-1;
  $('cutA').textContent='Open '+cutRuns[1].title.toLowerCase();
  $('cutB').textContent='Open '+cutRuns[2].title.toLowerCase();
  $('cutStory').textContent=paired?
    'Place a black cell every seven sites from depth 2 and add black cells at depths 3 and 5. Compare the endless pattern with two finite cuts. Which one fails as soon as the first missing spike is felt?':
    'Keep depth 1 and every even depth black. Compare two cuts of this endless stripe. The first difference arrives on an odd tick, when either colour is allowed.';
  drawCuts();
}
for(const [id,i] of [['cutA',1],['cutB',2]]) $(id).onclick=()=>{
  show(cutRuns[i]);
  $('experiment').scrollIntoView({block:'start'});
};
$('newCuts').onclick=()=>compareCuts(paired?cutSize===13?3:cutSize+1:cutSize===30?4:cutSize+2);

function testMode(mode) {
  paired=mode==='paired';
  choose('tests',mode);
  $('ruleText').innerHTML=paired?
    '<b>Start white. Be black on every odd tick.</b> Two successive even readings (like 2 and 4) must never both be white.':
    '<b>Be black on every even tick, starting at 0.</b> Odd ticks are free. Two ticks in a row can never both be white.';
  catalogue=census();
  const {total,early,after,last,rows}=catalogue;
  $('early').textContent=`${(100*early/total).toFixed(1)}% of rows up to width 24 fail by tick 2.`;
  const record=rows[19].counts.length-1;
  bucket=[19,record];
  cases=[finite('Fails at once',paired?12345:12344),finite(paired?'Two white evens':'Short run',paired?2:1),
    finite('Width 20 record',rows[19].witness[record]),pattern(paired?11:12),pattern(paired?12:14),reference()];
  gallery('examples',cases.map(r=>({title:r.title,subtitle:r.fail<0?'Keeps passing':`Fails at tick ${r.fail}`,preview:ctx=>preview(r,ctx)})),i=>show(cases[i]));
  show(cases[2]);
  $('censusIntro').textContent=`The browser tested every nonempty row up to width 24 using the ${paired?'odd ticks and pairs':'black on even ticks'} rule above. Of ${fmt(total)} starting rows, ${fmt(early)} failed by tick 2.`;
  $('summary').innerHTML=`<p><strong>${(100*early/total).toFixed(1)}%</strong>failed by tick 2</p><p><strong>${fmt(after)}</strong>first failed after the last black arrived</p><p><strong>Tick ${last}</strong>latest failure of all</p>`;
  drawCensus();
  compareCuts(paired?11:12);
}
for(const b of $('tests').children)b.onclick=()=>testMode(b.value);
testMode('paired');
