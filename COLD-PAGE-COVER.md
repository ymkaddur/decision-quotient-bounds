# Acquisition with a price per read and a finite scratch buffer

The inputs are a sorted set of required cold page indices, a scratch capacity in pages, a nonnegative start price, and a nonnegative price per page. A read may include a warm or unrequested gap. A consumer which retains a pointer across a scratch rewrite must own or pin that view.

With room for the entire range, first charge the contiguous required runs. At each gap the incremental cost is the smaller of one new start or the price of reading that gap. The Lean module proves a lower bound for every vector of split/join choices and constructs a minimizing choice. It also checks the strict loss of correlation that can arise when bounds are maximized independently at successive times.

When scratch is bounded, independently joining cheap gaps can exceed capacity. For sorted required indices x, minimize the prefix cost at i over earlier cuts j such that x[i−1] − x[j] + 1 fits. Each candidate adds one start and the price of that span. Any interval cover can be replaced at no greater cost by a partition into consecutive required-index groups: assign the first still uncovered index to a covering interval reaching farthest right, trim it to its assigned group, and continue. Both prices must be nonnegative and an operation must be able to read a contiguous interval. The executable kernel checks 7,690 instances against unrestricted set cover over all intervals.

For a versioned cache, include the identities of the two inherited caches in a state. The Python experiment applies each issued span, including the intervening pages, before carrying its state to the next observation. Its maximum-prefix program is checked against direct trajectory enumeration in 180 small families. This is a fixed-policy calculation. A measured acquisition time, uncertain consumer and device-host copy require independent evidence.

In the local short-prefix DeepSeek experiment the static device tier retained 534,333,440 payload bytes, all chosen before the prompt. Across three confirmed positions it needed 1,558,362,112 bytes of device-to-host copies to serve the original CPU consumers. This illustrates why identifying a sufficient resident set and proving a wall-clock benefit are distinct tasks. [Experimental discussion](https://github.com/ymkaddur/math-problems/issues/1#issuecomment-7290856881)

Run the portable oracle with Python 3.11 or later using `python scripts/cold_page_cover.py`. The branch uses the repository's pinned Lean toolchain and imports the new module from the library root.
