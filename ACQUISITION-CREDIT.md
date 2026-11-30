# Minimum initial credit for a paid, causally gated acquisition

A speculative read can save bytes on one observed trajectory and require an extra exact pass on another. The question is how much initial credit a fixed causal strategy needs to stay within the cumulative byte cost of the exact reference after every reachable exit. The unit is fixed throughout a comparison, for example aligned bytes completed by one reader. Time, traffic and memory require separate budgets.

## Fixed finite contract

Each interior node has two genuinely reachable successor outcomes. The strategy fixes the action before learning the hidden outcome. Its signed edge debt is all the work charged to that exit minus the reference work, including features, proposal, verification, fallback, version validation and restoration when relevant. Reachability and identity are given by an independent operator witness. Place extra nodes at internal payment boundaries if the guarantee must hold at those boundaries. A positive net exit can hide a transient overspend without such a node.

For a terminal node set the required credit to zero. For a fork with edge debts p and q and children x and y, use the maximum of zero, p + need(x), and q + need(y). Credit c covers all prefixes exactly when c is at least this value. The proof is induction. Both children must be solvent with the remaining credit, while the present credit must be nonnegative. For two fixed admissible strategies sharing the same initial information, the lesser of their two reserves is achievable by choosing one before the first hidden exit. Two hidden outcomes with debt vectors (1,0) and (0,1) require one unit. Selecting the favorable action separately after each exit would incorrectly return zero.

This is a finite-horizon specialization of the initial-credit recursion in energy games. M1's reachable-cycle amortization and M3's contextual policy interface are the relevant prior contributions. The application here couples an observed, paid punctuation event, a tile whose physical identity and lifetime are shared across two consumers, and an exact repair. The recurrence itself is standard. It neither synthesizes all controllers nor proves the captured debt tree describes future runs. A second consumer that arrives after the buffer has been reused needs a new acquisition.

## Measured instance

Three confirmed DeepSeek IDs on a short Portugal prefix cost 38,440,281,280 aligned bytes under the resident serial reference. In the same rotation, the verified proposal cost 31,387,976,896 bytes; forcing a wrong proposal, including its repair, cost 44,635,283,712 bytes. Relative to that reference the two observed debts are −7,052,304,384 and +6,195,002,432 bytes. The interventions force different proposals on the same input. Those two costs illustrate the recurrence. They are not two observed natural continuations of the same greedy prefix. A claim covering a population of proposals needs a reachability witness for each edge as well as cost bounds. Against the same verification performed with separate head scans the physically shared head saved 627,048,448 bytes. This reduction did not eliminate the penalty for a wrong proposal.

## Verification

The module imports Std under the repository's pinned Lean toolchain. The independent Python oracle exhaustively enumerates path prefixes over 16,900 depth-at-most-two trees with edge costs −2 through +2 and tests 118,300 initial-credit decisions. Run `python scripts/acquisition_credit_oracle.py` from the repository root. Its integer arithmetic compares the constructive recurrence with direct inspection of every prefix. A single sampled timing provides no sustained throughput guarantee.

[Control and experiment](https://github.com/ymkaddur/math-problems/issues/1#issuecomment-7286720197) · [M1's information and resources](https://github.com/ymkaddur/new-formal-computational-quant-maths/pull/45) · [M3's policy interface](https://github.com/ymkaddur/math-problems/pull/6)
