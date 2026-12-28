// How many strikes cross the centre, reach the right edge, and hold how many centre cells. node cross.js <page>
const fs=require('fs');const s=fs.readFileSync(process.argv[2],'utf8');
const E=new Function(s.slice(s.indexOf('const POP'),s.indexOf('/* The current strike:'))+`;return {build,bit,descend,cluster,lo,get blocks(){return blocks}}`)();
for(const w of ['','10','110','100','1100','1000','11010','11110000'])for(const T of [4096,16384]){E.build(T,w);
 const seen=new Map();let black=0;for(let t=0;t<=T;t++)if(E.bit(t,T)){black++;const d=E.descend(t,T),k=E.cluster(d.t,d.c);const o=seen.get(k.out)||{n:0,first:t,last:t,edge:false,k};o.n++;o.last=t;seen.set(k.out,o);}
 let edge=0,cells=0,multi=0,max=0,mo;for(const o of seen.values()){for(let u=o.k.top;u<=o.k.end&&!o.edge;u++)if(o.k.r[u]===T+u&&E.bit(u,T+u))o.edge=true;if(o.edge){edge++;cells+=o.n;}if(o.n>1)multi++;if(o.n>max){max=o.n;mo=o;}}
 console.log((w||'seed').padEnd(9),T,'black centre',black,'strikes',seen.size,'reach right edge',edge,'(holding',(100*cells/black).toFixed(1)+'% of black centre cells)','most in one',max,`rows ${mo.first}-${mo.last}`,'exit rows<T',[...seen.values()].filter(o=>o.k.end<T).length);}
