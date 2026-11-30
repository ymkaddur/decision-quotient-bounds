"""A seek-priced cover of cold pages, composed with paired, versioned cache histories."""
from itertools import combinations, product
from time import perf_counter

def cover(required, scratch, launch, unit):
    """Return a minimum-price program. A call may bridge warm or unrequested pages."""
    xs=sorted(set(required))
    assert scratch>=1 and launch>=0 and unit>=0
    prices=[0];prev=[]
    for stop in range(1,len(xs)+1):
        opts=[]
        for start in range(stop-1,-1,-1):
            length=xs[stop-1]-xs[start]+1
            if length>scratch:break
            opts.append((prices[start]+launch+length*unit,start))
        value,start=min(opts)
        prices.append(value);prev.append(start)
    calls=[];i=len(xs)
    while i:
        j=prev[i-1];calls.append((xs[j],xs[i-1]+1));i=j
    return prices[-1],list(reversed(calls))

def all_intervals(mask,n,scratch,launch,unit):
    """Independent set-cover oracle over ALL intervals, overlapping and non-tight ones included."""
    if not mask:return 0
    calls=[(((1<<end)-(1<<start))&mask,launch+(end-start)*unit) for start in range(n)
           for end in range(start+1,min(n,start+scratch)+1)]
    best={0:0}
    for covered in range(mask+1):
        if covered not in best:continue
        for hit,cost in calls:
            target=covered|hit
            if target!=covered:best[target]=min(best.get(target,float("inf")),best[covered]+cost)
    return best[mask]

def exhaustive_cover():
    cases=0
    for n in range(1,8):
        for mask,scratch,(start,unit) in product(range(1<<n),range(1,n+1),[(0,1),(1,0),(1,1),(3,1),(7,2)]):
            required={i for i in range(n) if 1<<i & mask}
            price,calls=cover(required,scratch,start,unit)
            assert price==all_intervals(mask,n,scratch,start,unit)
            assert all(b-a<=scratch for a,b in calls) and required<={v for a,b in calls for v in range(a,b)}
            cases+=1
    return cases

def transact(cache,epoch,demand,capacity,span,launch,unit):
    """All returned pages enter LRU in source order. Version is part of the key."""
    history=list(cache)
    cold=[p for p in set(demand) if (epoch,p) not in history]
    price,calls=cover(cold,span,launch,unit)
    # Pin all requested hits for this transaction in an owned consumer view before acquisitions.
    # Future cache charges include warm pages reread inside a selected bridge.
    for p in sorted(set(demand)-set(cold)):
        history.remove((epoch,p));history.append((epoch,p))
    for start,end in calls:
        for p in range(start,end):
            key=(epoch,p)
            if key in history:history.remove(key)
            history.append(key)
            if len(history)>capacity:history.pop(0)
    return tuple(history), price

def hist_dp(initial, epochs, edges,phase_cost):
    # Scores grouped by released observation prefix AND both physical cache states.
    cohort={((),s):0 for s in initial};worst=0
    for epoch in epochs:
        nxt={}
        for (prefix,state),score in cohort.items():
            for tag,target,debt in edges(state,epoch,phase_cost):
                key=(prefix+(tag,),target)
                nxt[key]=max(nxt.get(key,-10**15),score+debt)
                worst=max(worst,score+debt)
        cohort=nxt
    return worst

def tree_oracle(states,epochs,edges,cost):
    def visit(s,t,bal):
        if t==len(epochs):return max(0,bal)
        return max([0,bal]+[visit(next_state,t+1,bal+delta) for _,next_state,delta in edges(s,epochs[t],cost)])
    return max(visit(s,0,0) for s in states)

def pair_edges(state,epoch,policy):
    world,a,b=state
    for choice in (0,1):
        observation=(choice+world)%2
        if policy==0:proposal=()
        else:proposal=([1,3],[])[observation]
        request=[world,2+choice]
        a1,c1=transact(a,epoch,[*request,*proposal],3,3,4,1)
        b1,c0=transact(b,epoch,request,3,3,4,1)
        # A paid 1-unit detector whenever this policy can make a proposal.
        yield observation,(world,a1,b1),c1-c0+int(policy!=0)

def finite():
    cover_cases=exhaustive_cover()
    initial=[(w,((0,a),),((0,b),)) for w,a,b in product(range(2),range(3),range(3))]
    experiments=0;worst=0
    for depth in range(1,5):
        for epochs in product((0,1),repeat=depth):
            for policy in (0,1):
                for cohort in (initial,initial[:9],initial[::3]):
                    got=hist_dp(cohort,epochs,pair_edges,policy)
                    assert got==tree_oracle(cohort,epochs,pair_edges,policy)
                    experiments+=1;worst=max(worst,got)
    bridge=cover([0,2],3,4,1);separate=cover([0,2],2,4,1)
    assert bridge==(7,[(0,3)]) and separate==(10,[(0,1),(2,3)])
    # Charge A=4 now and B=4 later. Recombining hidden worlds would invent a debt of 8.
    d=[[4,0],[0,4]]
    true=max(max(sum(row[:j]) for j in (0,1,2)) for row in d)
    detached=sum(map(max,zip(*d)))
    assert (true,detached)==(4,8)
    return dict(exhaustive_extent_instances=cover_cases,conditional_credit_oracles=experiments,maximum_test_debt=worst,
                warm_gap=dict(demand=[0,2],resident=[1],start_cost=4,page_cost=1,span3=bridge,span2=separate),
                state_correlation=dict(debts=d,least=true,per_level_envelope=detached),
                conditions="fixed policy, paid observations, finite reachable edges, read-at-start price and per-page linear price, rectangular unit pages, owned or pinned consumer view, exact version key",
                excluded="A USB or NVMe hardware sector counter, future route prediction, optimal policy synthesis, end-to-end speedup")

if __name__=="__main__":
    import sys,json
    stamp=perf_counter();r=finite();r["elapsed_s"]=perf_counter()-stamp
    if "--record" in sys.argv:
        from expediente import HERE,read,sha,save
        h=read(HERE/"auditoria/REPLAY_HISTORICO.json");d=h["wrong_vs_serial_B"]
        r["empirical_window"]=dict(charge_B=d,gain_B=-h["accepted_vs_serial_B"],zero_credit_attempt=False,
            credit_8_GiB=8<<30,remaining_after_observed_wrong_B=(8<<30)-d,
            limit="Calibrated exits of PT04 only. Unmeasured routes and successor cache debt need independent bounds.")
        r["code_sha256"]=sha(HERE/"credito_paginas.py");save(HERE/"CAUSAL_CREDIT_RESULTS.json",r)
    print(json.dumps(r))
