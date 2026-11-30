"""Compare backward credit synthesis to exhaustive, independent path-prefix enumeration."""
from itertools import product
import json
from pathlib import Path
def need(t):
    if t is None:return 0
    p,q,x,y=t
    return max(0,p+need(x),q+need(y))
def paths(t):
    if t is None:return [()]
    p,q,x,y=t
    return [(p,*s) for s in paths(x)]+[(q,*s) for s in paths(y)]
def oracle(t):
    return max(sum(s[:i]) for s in paths(t) for i in range(len(s)+1))
def test():
    leaves=[None]+[(a,b,None,None) for a,b in product(range(-2,3),repeat=2)]
    n=0;initial=0
    for p,q in product(range(-2,3),repeat=2):
        for x,y in product(leaves,repeat=2):
            t=(p,q,x,y);v=need(t)
            assert v==oracle(t)
            for c in range(-1,6):
                safe=all(c>=sum(path[:i]) for path in paths(t) for i in range(len(path)+1))
                assert safe==(c>=v);initial+=1
            n+=1
    assert min(need((1,0,None,None)),need((0,1,None,None)))==1
    return {"trees":n,"credit_checks":initial,"fixed_policy_depth":2,"edge_debt_integers":[-2,-1,0,1,2]}
if __name__=="__main__":print(json.dumps(test()))
