"""Exhaustive check independent of the local gap rule, including bounded windows."""
from itertools import combinations, product

def partitions(pages, fee, rate, limit):
    choices = []
    for separators in product([0, 1], repeat=len(pages)-1):
        cuts = [0] + [i+1 for i,x in enumerate(separators) if x] + [len(pages)]
        lengths = [pages[b-1]-pages[a]+1 for a,b in zip(cuts,cuts[1:])]
        if max(lengths) <= limit:
            choices.append(sum(fee+rate*n for n in lengths))
    return min(choices)

def dynamic(pages, fee, rate, limit):
    best = [0]
    for j,p in enumerate(pages):
        best.append(min(best[i]+fee+rate*(p-pages[i]+1) for i in range(j+1)
                        if p-pages[i]+1<=limit))
    return best[-1]

def main():
    count = unlimited = 0
    for n in range(1,6):
        for pages in combinations(range(7),n):
            for fee,rate,cap in product((0,2,5),(1,2),(2,4,8)):
                reference = partitions(pages,fee,rate,cap)
                assert dynamic(pages,fee,rate,cap)==reference
                count += 1
                if cap>=pages[-1]-pages[0]+1:
                    local = fee+rate*n+sum(min(fee,rate*(b-a-1)) for a,b in zip(pages,pages[1:]))
                    assert reference==local
                    unlimited+=1
    assert partitions((0,1,2),3,1,2)==9 and partitions((0,1,2),3,1,3)==6
    print(f"{count} finite cases, {unlimited} unbounded formula checks and one cap counterexample.")
if __name__=="__main__":
    main()
