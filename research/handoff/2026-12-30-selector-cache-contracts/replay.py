"""Exact finite tests of the cache contracts in the accompanying technical note.

The formula construction mirrors the public Apache-2.0 CSLib Frontier
SelectorResidual module at merge 950a404e5257ead9e8741f16eb69efce585e7c0e.
Tests use no Lean executable or paid services; they are not a new kernel audit.
"""
from collections import Counter
from itertools import product
import json

def pos(v): return (v, True)
def neg(v): return (v, False)
def base(n):
    f=[]
    for i in range(n):
        a=("anchor",i); m=("marker",i); s=("selector",i)
        f.append((pos(("hub",)),pos(a)))
        f.extend((neg(a),pos(("tag",i,j))) for j in range(4+2*i))
        f.extend(((pos(s),pos(a),pos(m)),(neg(s),neg(a),pos(m))))
    A,B=("A",),("B",)
    return f+[(pos(("hub",)),pos(A)),(pos(A),pos(B)),(pos(A),neg(B)),
              (neg(A),pos(B)),(neg(A),neg(B))]

def fingerprint(f,s):
    assignment={("selector",i):v for i,v in enumerate(s) if v is not None}
    counts=Counter()
    for clause in f:
        if any(v in assignment and assignment[v]==pol for v,pol in clause): continue
        counts.update((v,pol) for v,pol in clause if v not in assignment)
    vertices={v for v,p in counts}
    # Invariant of arbitrary injective variable renaming and signed-occurrence permutation.
    return tuple(sorted((counts[v,True],counts[v,False]) for v in vertices))

def children(s,i):
    return [s[:i]+(v,)+s[i+1:] for v in (False,True)]

def all_states(n): return list(product((None,False,True),repeat=n))
def least_choice(s): return next(i for i,v in enumerate(s) if v is None)
def prefix_tree(n, chooser):
    states={(None,)*n}
    frontier=[(None,)*n]
    while frontier:
        s=frontier.pop()
        if None not in s: continue
        for t in children(s,chooser(s)):
            assert t not in states
            states.add(t);frontier.append(t)
    return states

def replay(n):
    all_s=all_states(n)
    f=base(n)
    fp={s:fingerprint(f,s) for s in all_s}
    # All-state fingerprint injection verifies the source's separation mechanism in finite cases.
    assert len(set(fp.values()))==3**n
    completed={s for s in all_s if None not in s}
    zero=(False,)*n
    keys={s:s if None not in s else zero for s in all_s}
    assert len({keys[s] for s in completed})==2**n
    assert keys[(None,)*n] in completed
    # Even stronger all-child closure holds for the 2^n-key complete-only construction.
    for s in all_s:
        assert keys[s] in completed
        for i,v in enumerate(s):
            if v is None: assert all(keys[t] in completed for t in children(s,i))
    fixed=prefix_tree(n,least_choice)
    def adaptive(s):
        ids=[i for i,v in enumerate(s) if v is None]
        return ids[-1] if sum(v is True for v in s)%2 else ids[0]
    adapt=prefix_tree(n,adaptive)
    assert len(fixed)==len(adapt)==2**(n+1)-1
    # Fixed-prefix set is closed under an existential next choice.
    assert all(None not in s or all(t in fixed for t in children(s,least_choice(s))) for s in fixed)
    # Universal closure: BFS adding both outcomes of every missing position.
    reachable={(None,)*n}; queue=[(None,)*n]
    while queue:
        s=queue.pop()
        for i,v in enumerate(s):
            if v is None:
                for t in children(s,i):
                    if t not in reachable: reachable.add(t);queue.append(t)
    assert reachable==set(all_s)
    return {"n":n,"complete_only_keys":len(completed),
            "state_sound_existential_keys":len(fixed),
            "state_sound_universal_keys":len(reachable),
            "adaptive_tree_states":len(adapt),"distinct_degree_fingerprints":len(set(fp.values()))}

if __name__=="__main__":
    rows=[replay(n) for n in range(8)]
    print(json.dumps({"classification":"exact finite Python reproduction; no new Lean result",
                      "cases":rows,"total_partial_states":sum(3**n for n in range(8)),
                      "total_complete_states":sum(2**n for n in range(8))},indent=2))
