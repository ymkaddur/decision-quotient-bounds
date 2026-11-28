"""Independent exact enumerations of geometric pooling with an unknown first argument."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
from pathlib import Path
import json
from check_order import lower_layers, partitions, witness

def check(log_weights,edges):
    n=len(log_weights)
    m=lcm(*range(1,n+1))
    scores=tuple(F(t) for t in log_weights)
    fit=lower_layers(scores,edges)
    def weights(v):
        assert all((m*t).denominator==1 for t in v)
        return tuple(F(2)**int(m*t) for t in v)
    before=weights(scores)
    after=weights(fit)
    q=tuple(v/sum(before) for v in before)
    r=tuple(v/sum(after) for v in after)
    z=sum(after)/sum(before)
    # Construct a flow in multiples of m log(2) for the log likelihoods.
    scale=sum(scores)+n
    a=tuple((v+1)/scale for v in scores)
    b=tuple((v+1)/scale for v in fit)
    f=witness(a,b,edges)
    divergence=[F(0)]*n
    for i,j,v in f:
        v=F(v)*scale*m
        assert r[i]==r[j]
        divergence[i]+=v;divergence[j]-=v
    assert all(divergence[i]==m*(scores[i]-fit[i]) for i in range(n))
    assert all(r[i]<=r[j] for i,j in edges)
    feasible=[]
    for blocks in partitions(n):
        alt=list(scores)
        for block in blocks:
            avg=sum(scores[i] for i in block)/len(block)
            for i in block:alt[i]=avg
        if all(alt[i]<=alt[j] for i,j in edges):feasible.append(sum(weights(alt))/sum(before))
    # The law exp(-KL) at a feasible block-stationary point equals its normalizer.
    assert z==max(feasible)
    for i in range(n):assert r[i]*z==after[i]/sum(before)
    assert z<=1
    return q,r,z

def run(smoke):
    counts={}
    for n in range(1,4 if smoke else 5):
        pairs=list(combinations(range(n),2))
        total=0
        for mask in range(1<<len(pairs)):
            edges=[edge for j,edge in enumerate(pairs) if mask>>j & 1]
            for raw in product((0,1),repeat=n):
                check(raw,edges);total+=1
        counts[n]=total
    q,r,z=check((2,1,0),[(0,1),(0,2)])
    _,_,cycle=check((2,1,0),[(0,1),(1,2),(2,0)])
    return dict(cases=counts,cyclic_normalizer=str(cycle),example=dict(observed=list(map(str,q)),
          closest_wrong=list(map(str,r)),exp_minus_optimum=str(z)),
          domain="positive weights proportional to powers of two; weak order; two independent constructions")

if __name__=="__main__":
    ap=ArgumentParser();ap.add_argument("--smoke",action="store_true");ap.add_argument("--out",type=Path)
    a=ap.parse_args();obj=run(a.smoke)
    if a.out:
        with a.out.open("x",encoding="utf-8",newline="\n") as f:f.write(json.dumps(obj,sort_keys=True,indent=2)+"\n")
    print(json.dumps(obj,sort_keys=True))
