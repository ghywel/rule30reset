"""Paired suffix tests, using the exact I318 local branch enumerator."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'gemini'))
from clock_phase_pairs import last_depth
for span in (2,1):
    words=[0]
    for n in range(span+2,28):
        words=[v for w in words for v in [w*2,w*2+1]
               if not any(last_depth(u,n,span,23) for u in (v,v^((1<<n)-1)))]
        print(span,n,len(words),[format(v,'0%db'%n)[::-1] for v in words[:4]],flush=True)
        if not words or len(words)>30:break
