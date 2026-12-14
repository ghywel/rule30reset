'use strict';

// All bit strings here read west to east. In a mask, the western bit is the low bit.
function allowed(key, w) {
  let out=0;
  for(let x=key;x<1<<19;x+=1<<w){
    let y=x;
    for(let t=0;t<8;t++) y^=(y>>>1)|(y>>>2);
    out|=1<<(y&7);
  }
  return out;
}
const vals=sequence(8,i=>i);
const maskOf=f=>vals.reduce((m,v)=>m|(f(v)?1<<v:0),0);
const bit=(x,j)=>(x>>j)&1;
const sign=i=>i>0?'+'+i:String(i);

function seedTest(age,w,first,last,target) {
  // Build a prefix test at every interior site. The two shared bits must agree.
  const input=pyramid(age)[age], n=input.length-16, memo=new Map();
  const raw=sequence(n,j=>{
    const key=input.slice(j,j+w).reduce((x,b,i)=>x|(b<<i),0);
    if(!memo.has(key)) memo.set(key,allowed(key,w));
    return memo.get(key);
  });
  const m=raw.slice(0,-2);
  m[n-3]&=maskOf(x=>[1,2].every(j=>raw[n-3+j] & maskOf(y=>bit(y,0)===bit(x,j))));
  for(let i=1;i<m.length;i++) m[i]&=maskOf(x=>m[i-1]&(3<<(2*(x&3))));
  for(let i=m.length-2;i>=0;i--) m[i]&=maskOf(x=>m[i+1]&(17<<(x>>1)));
  const start=first+age-8, len=last-first+1;
  const masks=m.slice(start,start+len-2);
  const words=[];
  for(let x=0;x<1<<len;x++)
    if(masks.every((mask,i)=>mask&(1<<((x>>>i)&7)))) words.push(x);
  return {sites:sequence(len,i=>sign(first+i)),words,index:target-first,masks,
    title:'Seed · tick '+(age+8),source:'Start at seed tick '+age+'. Each test reads '+w+
      ' of the 17 possible ancestors of its first output. We join all overlapping tests and display the possible patterns on this interval. The tests allow some histories that the full input rules out.',
    read:i=>{
      // Only this site's 17-bit cone, independent of the local mask calculation.
      let x=input.slice(start+i,start+i+17);
      for(let t=0;t<8;t++) x=sequence(x.length-2,k=>rule(x[k],x[k+1],x[k+2]));
      return x[0];
    }};
}
function constructed(title,sites,rows,index,source) {
  return {title,sites,words:rows.map(s=>parseInt([...s].reverse().join(''),2)),index,source};
}
const setups={
  nine:()=>seedTest(101,11,-3,7,3),
  seven:()=>seedTest(262,13,236,248,247),
  four:()=>seedTest(251,13,218,221,218),
  choice:()=>seedTest(84,13,-15,-13,-13),
  opposite:()=>constructed('Tick 2 · opposite',[2,6],['01','10'],0,
    'Start with 0 000 ? 000 1. Two ticks later the left midpoint copies the unknown bit. The right midpoint flips it.'),
  same:()=>constructed('Tick 2 · equal',[2,6],['00','11'],0,
    'Start with 1 000 ? 000 1. The two midpoints both flip the same hidden bit two ticks later.'),
  stripe:()=>constructed('Tick 15 · five sites',[-16,11,12,13,14],['01111','10000'],0,
    'Keep sites −31 through −2 white. Leave −1 free. Alternate black and white from 0 through 14, beginning black. Even with arbitrary cells outside, these are the only two answers. The sites are drawn equally spaced for readability.'),
  both:()=>constructed('Tick 126 · two holes',[119,120,121,122,123,124,125],
    ['0000000','0010000','1001011','1111011'],1,
    'Start with an alternating stripe from 0 through 126, beginning black. The seven bits immediately to its left, nearest first, are b, 0, 1, 1, u, 0, 0. Site 120 becomes the product of b and u.'),
  marker:()=>constructed('Tick 1 · one white',[-1,1,4,7,10,13,16,19],
    sequence(8,i=>'1'.repeat(i)+'0'+'1'.repeat(7-i)),3,
    'Start with six copies of ??0 followed by ?1 in a sea of white. Impose black at sites 3j and 3j+2 on the next tick for j from 0 to 5. This leaves a single white among the eight sites shown.')
};
const lessons={
  nine:['A one-way implication','Site +3 can be white or black. One answer settles nine other cells at once and leaves just one unknown. Try both answers, or read the actual colour.'],
  seven:['Two different outcomes','Site +247 always matches +248. A white answer also decides six more sites.'],
  four:['Hidden parity','These four sites always have an odd number of black cells. Reading the two middle sites determines both outer ones. No pair must always match or disagree.'],
  choice:['A better first question','Start at −13. If it is white, only −14 remains undecided. If it is black, only −15 remains. Two carefully chosen readings always suffice.'],
  opposite:['Opposite colours','Two gaps share a hidden endpoint. Their other endpoints differ, so the two future midpoints must differ too.'],
  same:['Matching colours','The outer endpoints match. The two midpoints must therefore show the same colour.'],
  stripe:['A 30-site span','The first cell copies a hidden bit. The four cells on the right show its opposite. Reading any of the five solves them all.'],
  both:['An interaction','Sites 119 and 121 are free. Site 120 is black exactly when both are black. A black reading there solves everything.'],
  marker:['The last white','There must be one white among these eight sites. Any white reading settles everything. A black reading rules out just one possibility.']
};
let model, chosen, trail, baseline;
const activeWords=()=>model.words.filter(x=>trail.every(p=>bit(x,p.i)===p.v));
function forced(rows) {
  return model.sites.map((_,j)=>rows.every(x=>bit(x,j)===bit(rows[0],j))?bit(rows[0],j):null);
}
const countKnown=values=>values.filter(x=>x!=null).length;
const splitAt=(rows,j)=>[rows.filter(x=>!bit(x,j)),rows.filter(x=>bit(x,j))];

// Compute the exact costs for the displayed sites alone.
function fixedCost(rows) {
  let best=model.sites.length;
  for(let s=0;s<1<<model.sites.length;s++) {
    let n=0;
    for(let x=s;x;x&=x-1)n++;
    if(n<best && new Set(rows.map(x=>x&s)).size===rows.length) best=n;
  }
  return best;
}
const memo=new Map();
function adaptive(rows) {
  if(rows.length<=1) return 0;
  const key=rows.join();
  if(memo.has(key))return memo.get(key);
  let best=rows.length-1;
  const lower=Math.ceil(Math.log2(rows.length));
  for(let j=0;j<model.sites.length && best>lower;j++){
    const [a,b]=splitAt(rows,j);
    if(!a.length||!b.length)continue;
    best=Math.min(best,1+Math.max(adaptive(a),adaptive(b)));
  }
  memo.set(key,best);
  return best;
}
const colour=v=>v==null?'unknown':v?'black':'white';
function tile(value,kind='',button=false) {
  const el=document.createElement(button?'button':'span');
  el.className='bit '+(value==null?'hole ':value?'dark ':'')+kind;
  el.textContent=value??'?';
  return el;
}
function slot(bar,element,label,bottom=false) {
  const wrap=document.createElement('div');
  wrap.className='slot';
  if(label!=null) {
    const name=document.createElement('small');
    name.textContent=label;
    wrap.append(name);
  }
  if(bottom)wrap.prepend(element);
  else wrap.append(element);
  bar.append(wrap);
}
function rowView(bar,values,main) {
  bar.replaceChildren();
  bar.style.setProperty('--n',values.length);
  values.forEach((v,j)=>{
    const marked=trail.some(p=>p.i===j);
    const kind=chosen===j?(main?'chosen':'given'):marked?'given':baseline[j]==null&&v!=null?'new':'';
    const el=tile(v,kind,main&&v==null);
    el.setAttribute('aria-label','Site '+model.sites[j]+', '+colour(v));
    if(main&&v==null) {
      el.setAttribute('aria-pressed',String(j===chosen));
      el.onclick=()=>{chosen=j;render();$('live').children[j].querySelector('button').focus({preventScroll:true});};
    }
    slot(bar,el,main?model.sites[j]:null);
  });
}
function render() {
  const rows=activeWords(), now=forced(rows), undecided=now.length-countKnown(now);
  if(chosen<0||now[chosen]!=null) chosen=now.indexOf(null);
  $('remain').textContent=undecided+' unknown · '+rows.length+' pattern'+(rows.length===1?'':'s');
  $('which').textContent=model.title;
  rowView($('live'),now,true);
  $('forks').hidden=chosen<0;
  $('take').hidden=chosen<0||!model.read||trail.some(p=>!p.real);
  $('undo').disabled=!trail.length;
  $('reset').disabled=!trail.length&&chosen===model.index;
  let last=trail.at(-1);
  const hypothetical=trail.some(p=>!p.real);
  let text=last?(last.real?'Read':'Set')+' site '+model.sites[last.i]+' to '+colour(last.v)+'. '+
    (last.gain?'That settles '+last.gain+' other '+(last.gain===1?'cell. ':'cells. '):'That settles no other cell yet. '):'';
  if(hypothetical)text+='This branch depends on your assumed colours. ';
  if(chosen>=0) {
    const branches=splitAt(rows,chosen);
    branches.forEach((branch,v)=>{
      const answer=forced(branch),gain=countKnown(answer)-countKnown(now)-1;
      const parent=$('fork'+v),bar=document.createElement('div');
      const title=document.createElement('div');
      title.className='pair';
      title.innerHTML='<span>If site '+model.sites[chosen]+' is '+colour(v)+' · <b>'+gain+' more fixed</b></span>';
      const button=document.createElement('button');
      button.textContent='Try '+colour(v);
      button.onclick=()=>supply(v,false);
      title.append(button);
      bar.className='band';
      rowView(bar,answer,false);
      parent.replaceChildren(title,bar);
    });
    text+='Site '+model.sites[chosen]+' splits the possibilities into '+branches[0].length+' white and '+branches[1].length+' black.';
    $('take').textContent='Read site '+model.sites[chosen]+' from the seed';
  } else text+='Every displayed colour is fixed.';
  $('verdict').textContent=text;
  $('words').replaceChildren();
  for(const x of rows) {
    const word=document.createElement('span');
    word.className='word';
    word.setAttribute('role','img');
    word.setAttribute('aria-label',model.sites.map((_,j)=>bit(x,j)).join(''));
    model.sites.forEach((_,j)=>{
      const el=document.createElement('span');
      el.className=(bit(x,j)?'dark ':'')+(chosen===j?'active':'');
      word.append(el);
    });
    $('words').append(word);
  }
  const best=adaptive(rows), suggest=$('suggest');
  let costText='<h3>Readings still needed</h3><div class="pair">Chosen in advance <b>'+fixedCost(rows)+'</b></div>'+
    '<div class="pair">Chosen as we go <b>'+best+'</b></div>';
  suggest.hidden=chosen<0;
  if(chosen>=0) {
    const moves=model.sites.flatMap((label,j)=>{
      if(now[j]!=null)return [];
      const [a,b]=splitAt(rows,j);
      return [{j,label,cost:1+Math.max(adaptive(a),adaptive(b)),largest:Math.max(a.length,b.length)}];
    }).sort((a,b)=>a.cost-b.cost||a.largest-b.largest||a.j-b.j);
    const selected=moves.find(z=>z.j===chosen), first=moves[0];
    costText+='<div class="pair">Starting at '+selected.label+' <b>'+selected.cost+'</b></div>';
    suggest.textContent=chosen===first.j?'An optimal site is selected':'Select an optimal site ('+first.label+')';
    suggest.disabled=chosen===first.j;
    suggest.onclick=()=>{chosen=first.j;render();$('live').children[chosen].querySelector('button').focus();};
  }
  $('costs').innerHTML=costText+'<p class="note">Minimum to guarantee every displayed answer, even in the worst case. Only the sites shown may be queried.'+
    (chosen>=0?' The last count includes the selected site and allows later choices to depend on each answer.':'')+'</p>';
}
function supply(v,real) {
  const rows=activeWords(), next=rows.filter(x=>bit(x,chosen)===v);
  if(!next.length) {
    $('verdict').textContent='The real reading contradicts a previous assumption. Undo it to continue.';
    return;
  }
  trail.push({i:chosen,v,real,gain:countKnown(forced(next))-countKnown(forced(rows))-1});
  chosen=-1;
  render();
}
function loadExample() {
  model=setups[$('case').value]();
  memo.clear();
  chosen=model.index;trail=[];baseline=forced(model.words);
  $('source').textContent=model.source;
  readout('description',...lessons[$('case').value]);
  render();
}
$('case').onchange=loadExample;
$('take').onclick=()=>supply(model.read(chosen),true);
$('undo').onclick=()=>{chosen=trail.pop().i;render();};
$('reset').onclick=loadExample;
loadExample();

// A click on a midpoint edits a known parity. One endpoint suffices in either direction.
const names='ABCDEFGH', midpoints=[1,0,1,1,0,0,1];
let anchor=0,supplied=-1,h=2;
function drawChain() {
  const x=Array(8).fill(null);
  if(supplied>=0) {
    x[anchor]=supplied;
    for(let j=anchor+1;j<8;j++)x[j]=x[j-1]^midpoints[j-1];
    for(let j=anchor-1;j>=0;j--)x[j]=x[j+1]^midpoints[j];
  }
  for(const id of ['ends','bridges']){
    $(id).style.setProperty('--n',id==='ends'?8:7);
    $(id).replaceChildren();
  }
  x.forEach((v,j)=>{
    const el=tile(v,j===anchor?'chosen':v!=null?'new':'',true);
    el.setAttribute('aria-label','Supply endpoint '+names[j]+', '+colour(v));
    el.setAttribute('aria-pressed',String(j===anchor));
    el.onclick=()=>{anchor=j;supplied=v??-1;drawChain();};
    slot($('ends'),el,names[j]);
  });
  midpoints.forEach((v,j)=>{
    const el=tile(v,'',true);
    el.setAttribute('aria-label','Change midpoint '+names.slice(j,j+2)+', currently '+colour(v));
    el.onclick=()=>{midpoints[j]^=1;drawChain();};
    slot($('bridges'),el,v?'≠':'=',true);
  });
  $('ask').textContent='Supply the colour of '+names[anchor];
  $('midtime').textContent='Known midpoints at tick '+fmt(h);
  $('reach').textContent=fmt(2*h-1)+' whites per gap. A and H are '+fmt(14*h)+' sites apart and must '+
    (midpoints.reduce((a,b)=>a^b)?'differ. ':'match. ')+(supplied<0?'Two complementary starting patterns remain.':'One supplied colour determines the other seven.');
  choose('supply',supplied);choose('height',h);
}
for(const b of $('supply').querySelectorAll('button')) b.onclick=()=>{supplied=Number(b.value);drawChain();};
for(const b of $('height').querySelectorAll('button')) b.onclick=()=>{h=Number(b.value);drawChain();};
drawChain();
