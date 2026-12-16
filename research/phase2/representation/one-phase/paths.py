"""Diagnose the product ambiguities of windows.py by recurrence and markers."""
from windows import graph, low, even, step, gaussian


def product(width, name, obs):
    xs, f, r = graph(width)
    o = [obs(x) for x in xs]
    def label(i,j):
        a,b=o[i],o[j]
        return a if a is not None else b
    pairs = {(i,j) for i,a in enumerate(o) for j,b in enumerate(o)
             if a==b or a is None or b is None}
    def adj(E, v):
        return ((i,j) for i in E[v[0]] for j in E[v[1]] if (i,j) in pairs)
    def live(E,F):
        dead = {v for v in pairs if not any(True for _ in adj(E,v))}
        todo = list(dead)
        while todo:
            for p in adj(F,todo.pop()):
                if p not in dead and all(q in dead for q in adj(E,p)):
                    dead.add(p)
                    todo.append(p)
        return pairs-dead
    core = live(f,r) & live(r,f)
    diff = {v for v in core if (xs[v[0]]^xs[v[1]])&1}
    def reach(edges,start):
        seen=set(start)
        q=list(start)
        while q:
            for v in adj(edges,q.pop()):
                if v in core and v not in seen:
                    seen.add(v)
                    q.append(v)
        return seen
    mark = {v for v in core if label(*v)!=0}
    between = reach(f,mark)&reach(r,mark)
    print(width, 'mismatch', len(diff)//2, 'with 1 before/after/both',
          *[len(diff & a)//2 for a in [reach(f,mark),reach(r,mark),between]], flush=True)
    if width==7:
        for i,j in sorted(diff):
            if i<j:
                print(xs[i],xs[j],label(i,j),[(xs[a],xs[b]) for a,b in adj(f,(i,j)) if (a,b) in core])
    if not diff:
        return
    rem=core.copy()
    sccs=[]
    while rem & diff:
        v=min(rem&diff)
        s=reach(f,[v])&reach(r,[v])
        rem -= s
        if len(s)>1 or v in adj(f,v):
            if width == 12 and name in ('G','GB'):
                if len(s) < 20:
                    print('internal degrees',sorted(sum(j in s for j in adj(f,r)) for r in s))
                else:
                    # Return a closed pair path from a diagonal to a disagreement and back.
                    from collections import deque
                    def route(start, end):
                        queue = deque([[start]])
                        visited={start}
                        while queue:
                            path=queue.popleft()
                            if end(path[-1]):return path
                            for w in sorted(adj(f,path[-1])):
                                if w not in visited and w in s:
                                    queue.append(path+[w])
                                    visited.add(w)
                    if any(i==j for i,j in s):
                        p=route(v,lambda u:u[0]==u[1])
                        q=route(p[-1],lambda u:u==v)
                        both=q[:-1]+p
                        print('paired loop',[(xs[a],xs[b],label(a,b)) for a,b in both])
            sccs.append((len(s),len(s&diff),len(mark&s),len({xs[i] for i,j in s})))
    print('recurrent components (size,mismatches,possible ones,states)', sorted(set(sccs)),flush=True)


if __name__=='__main__':
    for w in [7,9,12]:
        for name,obs in [('B',lambda x:max(0,low(x)-1)%2),('H',lambda x:int(x%4==2)),
                         ('Bs',lambda x:even(step(x,0),w-1)),('G',lambda x:gaussian(x,w)),
                         ('GB',lambda x:gaussian(step(x,0),w-1))]:
            print(name, end=' ')
            product(w,name,obs)
