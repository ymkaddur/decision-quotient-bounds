# Certifying order changes from either argument of relative entropy

Let p and q be strictly positive finite probability laws. An edge a → b requires the value at a to be at most the value at b. Weak inequalities include ties. The cost in both experiments is forward relative entropy KL(p‖q).

## The first argument is observed

For a candidate optimizer r, supply at vertex i is pᵢ − rᵢ. Route this supply using nonnegative flows f on directed edges. An edge with positive flow must have rₐ = rᵦ. If r satisfies the entire desired order, any feasible q obeys

    KL(p‖q) − KL(p‖r) − KL(r‖q) = Σ fₐᵦ (log qᵦ − log qₐ).

To prove the identity, expand the logarithms. The difference is the pairing of p−r with log r−log q. Summing flow divergence against this function replaces the pairing with edge differences. Equal endpoint values cancel the log r terms. The remaining terms are nonnegative for every feasible q. Taking q=r attains the bound. Strict positivity makes equality in KL(r‖q) equivalent to coordinatewise equality. The identity, inequality, and two-point lower bound are formalized. The constructive procedure supplies the flow separately.

For one inversion pᵢ ≥ pⱼ, keep the other coordinates and replace those two by their arithmetic mean. The flow on i → j is half the difference. This yields the exact cost pᵢ log(2pᵢ/(pᵢ+pⱼ)) + pⱼ log(2pⱼ/(pᵢ+pⱼ)). A strict decision can be lost at equality under an adverse tie policy. For strictly reversed scores the same value is an infimum. Losing an entire specified top-k set requires at least one crossing, so minimize the single crossing costs. For strictly sorted probabilities the least expensive pair is at ranks k and k+1. This follows from the derivatives log(2a/(a+b)) and log(2b/(a+b)) with a≥b. For simultaneous inversions the constraint is an intersection. Overlapping pair costs can overstate its minimum.

## The second argument is observed

Let q be available to the observer while the correct ordering of p is unknown. Write u=−div f and Z=Σᵢ qᵢ exp(uᵢ). Let rᵢ=qᵢ exp(uᵢ)/Z. Expanding log(rᵢ/qᵢ) and using Σpᵢ=1 gives

    KL(p‖q) − KL(p‖r) = −log Z + Σ fₐᵦ(pᵦ−pₐ).

Any nonnegative flow gives a lower bound −log Z for every p satisfying its supported edges. When r is feasible and the supported edges tie under r, r attains that value. The supporting identity, bound, normalization, and attainment are formalized.

For an isolated edge with qᵢ>qⱼ set fᵢⱼ = (log qᵢ−log qⱼ)/2. Unnormalized masses are √(qᵢqⱼ) at both endpoints and q on all other vertices. The minimum is −log(1−(√qᵢ−√qⱼ)²). Only the observed candidate and a separately justified upper bound for KL(p‖q) are needed to certify strict ordering. Producing that upper bound is a separate computational obligation. This pair formula follows by substitution in the general theorem.

## Constructing and checking certificates

For positive input p, take the ordinary isotonic regression of p. For input q on the other side, take the ordinary isotonic regression of log q, exponentiate and normalize. For either regression the least-squares optimality conditions give a nonnegative flow on tight edges with divergence equal to input minus fit. Normalization of the first fit follows from conserved mass. In the second case the flow has log units. These conditions are the optimality conditions of a finite convex quadratic over a nonempty polyhedral order cone. The available verification direction in Lean starts with the flow. The programs construct and independently validate it on finite instances.

Repeatedly take the largest lower set with minimum mean in the remaining preorder. The union of tied minimizers is again a minimizer by additivity on unions and intersections. At its constant fitted value, every lower subset has nonnegative supply and the whole layer has zero supply. Equivalently each upper cut has nonpositive supply, so the directed transshipment on the layer is feasible by max-flow/min-cut. Removing this layer leaves minimum mean at least as large. This constructs a full certificate, including on directed cycles. Enumerating all subsets is exponential. Testing a proposed flow is linear in the vertex and edge counts. A second oracle exhausts partitions into equality blocks. For the arithmetic case it orders the objective by rational products. For the geometric case powers of two and a common exponent clear all roots.

With probabilities (4/5,1/10,1/10) and edges from the first vertex to the other two, the optimizer is uniform. Two flows of 7/30 suffice. The product of the two rational single-edge objectives exceeds the joint rational objective. The scripts print these rationals and test cycles, empty constraints, ties, and relabelings.

## Precedents, scope and reproduction

Isotonic regression and its relation to Bregman scores have an established literature. Relative entropy projection, maximum entropy and exponential tilting are classical. The contribution here is a matched pair of executable flow certificates with independent Lean statements for the same decision problem under two observation timings. [Jordan, Mühlemann and Ziegel, Annals of the Institute of Statistical Mathematics](https://doi.org/10.1007/s10463-021-00808-0) · [Csiszár, Annals of Probability](https://doi.org/10.1214/aop/1176996454)

The development covers strictly positive finite probabilities. It does not implement extended-real support semantics. No theorem here measures the cost of obtaining a divergence bound. Run the following at the repository root.

~~~text
lake build
scripts/audit.sh
python scripts/check_order.py
python scripts/check_observed_order.py
~~~

For a previously provisioned pinned Mathlib cache, the Python audit builds the standard default target in a fresh temporary directory and checks the axiom output. It takes the project, a new evidence directory, and the cache project as arguments in that order.
