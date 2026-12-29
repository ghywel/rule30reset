// The page's white strikes against a union-find reference. node page_test.js <page> [word]
const fs=require('fs');const s=fs.readFileSync(process.argv[2],'utf8');
const E=new Function(s.slice(s.indexOf('const POP'),s.indexOf('/* The current strike:'))+`;return {build,bit,lo,whites,findWhites,descend,get longest(){return longest}}`)();
const w=process.argv[3]||'';
for(const T of [33,256,1024]){E.build(T,w);const W=2*T+3,p=new Int32Array(W*(T+2)).map((_,i)=>i),f=x=>{while(p[x]!==x)x=p[x]=p[p[x]];return x;},ok=(t,c)=>t>=0&&t<=T&&c>=E.lo(t)&&c<=T+t&&!E.bit(t,c);
 for(let t=1;t<=T;t++)for(let c=E.lo(t);c<=T+t;c++)if(ok(t,c))for(const d of[-1,1])if(ok(t-1,c+d))p[f(t*W+c)]=f((t-1)*W+c+d);
 const size=new Map();for(let t=0;t<=T;t++)for(let c=E.lo(t);c<=T+t;c++)if(ok(t,c)){const r=f(t*W+c);size.set(r,(size.get(r)||0)+1);}
 let bad=0,n=0;for(let k=0;k<3000;k++){const t=Math.floor(Math.random()*(T+1)),c=E.lo(t)+Math.floor(Math.random()*(T+t-E.lo(t)+1));if(!ok(t,c))continue;n++;const q=E.whites(t,c),r=f(t*W+c);if(q.rows.length!==size.get(r)||new Set(q.rows.map((u,i)=>u*W+q.cols[i])).size!==q.rows.length||q.rows.some((u,i)=>f(u*W+q.cols[i])!==r)||q.ends.at(-1)!==q.rows.length)bad++;}
 E.findWhites();console.log(w||'seed',T,`white strikes wrong ${bad}/${n}, longest found ${E.longest[0]?.n}, true ${[...size.values()].reduce((a,b)=>Math.max(a,b))}`);}
