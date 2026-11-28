"""Exact certificates for finite order projections, using only Python's standard library."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import lcm, prod
import json
from pathlib import Path


def lower_layers(p, edges):
    """Repeated minimum-mean lower sets. The exponential enumeration is for small inputs."""
    remaining = set(range(len(p)))
    answer = [None] * len(p)
    while remaining:
        choices = []
        for k in range(1, len(remaining) + 1):
            for members in combinations(sorted(remaining), k):
                group = set(members)
                if all(b not in group or a not in remaining or a in group for a, b in edges):
                    choices.append((sum(p[i] for i in group) / k, group))
        value = min(v for v, _ in choices)
        layer = set.union(*(g for v, g in choices if v == value))
        assert sum(p[i] for i in layer) == value * len(layer)
        for i in layer:
            answer[i] = value
        remaining -= layer
    return tuple(answer)


def partitions(n):
    if n == 0:
        yield ()
        return
    for groups in partitions(n - 1):
        for b in range(len(groups)):
            yield groups[:b] + (groups[b] + (n - 1,),) + groups[b+1:]
        yield groups + ((n-1,),)


def exact_objective(p, r):
    """exp(N*KL) as a rational, avoiding logarithms when candidates must be ordered."""
    n = lcm(*(v.denominator for v in p))
    return prod((p[i] / r[i]) ** int(n * p[i]) for i in range(len(p)))


def partition_oracle(p, edges):
    candidates = set()
    for groups in partitions(len(p)):
        r = list(p)
        for group in groups:
            mean = sum(p[i] for i in group) / len(group)
            for i in group:
                r[i] = mean
        if all(r[a] <= r[b] for a, b in edges):
            candidates.add(tuple(r))
    return min(candidates, key=lambda r: exact_objective(p, r))


def witness(p, r, edges):
    """Residual capacities for a flow whose supplies are p-r on equal-level edges."""
    n = len(p)
    source, sink = n, n + 1
    arcs = {(a,b):F(1) for a,b in edges if r[a] == r[b] and a != b}
    for i, (u,v) in enumerate(zip(p,r)):
        if u>v: arcs[source,i] = u-v
        if u<v: arcs[i,sink] = v-u
    residual = dict(arcs)
    while True:
        prev = {source: None}
        queue = deque([source])
        while queue and sink not in prev:
            i=queue.popleft()
            for j in range(n+2):
                if j not in prev and residual.get((i,j),0)>0:
                    prev[j]=i
                    queue.append(j)
        if sink not in prev:
            break
        steps=[]
        j=sink
        while j != source:
            i=prev[j]
            steps.append((i,j))
            j=i
        amt=min(residual[e] for e in steps)
        for i,j in steps:
            residual[i,j]-=amt
            residual[j,i]=residual.get((j,i),0)+amt
    f = {(a,b):max(F(0), limit-residual.get((a,b),0)) for (a,b),limit in arcs.items()
         if a < n and b < n}
    assert all(p[i]-r[i] == sum(v for (a,b),v in f.items() if a==i)
                             -sum(v for (a,b),v in f.items() if b==i) for i in range(n))
    assert sum(r)==sum(p)==1 and all(r[a]<=r[b] for a,b in edges)
    assert all(v>=0 and r[a]==r[b] for (a,b),v in f.items())
    return [(a,b,str(v)) for (a,b),v in f.items() if v]


def check(raw,edges):
    p=tuple(F(x,sum(raw)) for x in raw)
    r=lower_layers(p,edges)
    f=witness(p,r,edges)
    assert r==partition_oracle(p,edges)
    return p,r,f


def experiments(smoke=False):
    p,r,f=check((8,1,1),[(0,1),(0,2)])
    _,r1,_=check((8,1,1),[(0,1)])
    _,r2,_=check((8,1,1),[(0,2)])
    joint=exact_objective(p,r)
    separate=exact_objective(p,r1)*exact_objective(p,r2)
    assert joint<separate
    counts={}
    for n in range(1,4 if smoke else 5):
        pairs=list(combinations(range(n),2))
        masks=range(1<<len(pairs))
        checked=0
        for mask in masks:
            edges=[edge for j,edge in enumerate(pairs) if mask>>j & 1]
            for raw in product((1,2), repeat=n):
                check(raw,edges)
                checked+=1
        counts[str(n)]=checked
    cycles=0
    for offsets in permutations((1,2,4)):
        check(offsets,[(0,1),(1,2),(2,0)])
        cycles+=1
    return dict(acyclic_labeled_in_fixed_topological_order=counts,cyclic_cases=cycles,
                overlapping_inversions=dict(p=list(map(str,p)),optimizer=list(map(str,r)),
                flow=f,exp_10_times_joint=str(joint),exp_10_times_sum_of_pair_minima=str(separate)),
                hypotheses="positive input masses; closed weak orders; direct KL")

if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--smoke",action="store_true")
    cli.add_argument("--out",type=Path)
    a=cli.parse_args()
    result=experiments(a.smoke)
    if a.out:
        with a.out.open("x",encoding="utf8",newline="\n") as out:
            out.write(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print(json.dumps(result,sort_keys=True))
