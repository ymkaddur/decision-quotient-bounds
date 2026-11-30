"""Weighted LRU first-touch debt oracle, using two independent implementations."""
from itertools import permutations, product


def simulate(initial, word, sizes, capacity):
    """MRU first. Each miss acquires exactly one indivisible object at its stated price."""
    cache = list(initial)
    hits = []
    for item in word:
        hits.append(item in cache)
        if hits[-1]:
            cache.remove(item)
        cache.insert(0, item)
        while sum(sizes[x] for x in cache) > capacity:
            cache.pop()
    return hits, cache


def witness(initial, word, sizes, capacity):
    universe = list(initial)
    answer = []
    for item in word:
        if item in universe:
            predecessors = universe[:universe.index(item)]
            answer.append(sizes[item] + sum(sizes[k] for k in predecessors) <= capacity)
            universe.remove(item)
        else:
            answer.append(False)
        universe.insert(0, item)
    return answer


def check(initial, other, word, sizes, capacity):
    hits, _ = simulate(initial, word, sizes, capacity)
    alt, _ = simulate(other, word, sizes, capacity)
    assert hits == witness(initial, word, sizes, capacity)
    assert alt == witness(other, word, sizes, capacity)
    previous = set()
    gain = loss = 0
    for item, first, second in zip(word, hits, alt, strict=True):
        if first != second:
            assert item not in previous
            assert item in (initial if first else other)
            if first:
                gain += sizes[item]
            else:
                loss += sizes[item]
        previous.add(item)
    assert gain <= sum(sizes[k] for k in initial) <= capacity
    assert loss <= sum(sizes[k] for k in other) <= capacity
    return gain, loss


def finite():
    alphabet = (0, 1, 2)
    count = 0
    for prices in ((1, 1, 1), (1, 2, 3)):
        sizes = dict(zip(alphabet, prices))
        for capacity in (3, 4):
            states = [p for n in range(4) for p in permutations(alphabet, n)
                      if sum(sizes[x] for x in p) <= capacity]
            for first, second in product(states, repeat=2):
                for word in product(alphabet, repeat=3):
                    check(first, second, word, sizes, capacity)
                    count += 1
    # Same contents in a different order. Touch 2 then 0 at capacity two.
    assert check((0, 1), (1, 0), (2, 0), {0:1, 1:1, 2:1}, 2) == (1, 0)
    return count


if __name__ == "__main__":
    print(f"{finite()} weighted LRU cases passed")
