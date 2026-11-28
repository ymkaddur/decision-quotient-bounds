import DecisionQuotient.ReverseOrderBarrier

namespace DecisionQuotient.OrderBarrierPins

open Finset Real OrderBarrier

example {n : ℕ} {p r q : Fin n → ℝ}
    (hp : ∀ k, 0 < p k) (hr : ∀ k, 0 < r k) (hq : ∀ k, 0 < q k)
    (mass : ∑ k, q k = ∑ k, r k) (f : Fin n → Fin n → ℝ)
    (positive : ∀ a b, 0 ≤ f a b)
    (supply : ∀ k, p k - r k = (∑ b, f k b) - ∑ a, f a k)
    (tied : ∀ a b, f a b = 0 ∨ r a = r b)
    (respect : ∀ a b, 0 < f a b → q a ≤ q b) :
    kl p r + kl r q ≤ kl p q ∧ kl p r ≤ kl p q :=
  order_barrier hp hr hq mass f positive supply tied respect

example {n : ℕ} {p q : Fin n → ℝ} {i j : Fin n}
    (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    (ij : i ≠ j) (pij : p j ≤ p i) (qij : q i ≤ q j)
    (mass : ∑ k, q k = ∑ k, p k) :
    kl p (fun k => if k = i ∨ k = j then (p i + p j) / 2 else p k) ≤ kl p q :=
  pair_minimum hp hq ij pij qij mass

example {n : ℕ} [NeZero n] {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (mass : ∑ i, p i = 1)
    (f : Fin n → Fin n → ℝ) (pos : ∀ i j, 0 ≤ f i j)
    (ord : ∀ i j, 0 < f i j → p i ≤ p j) :
    -log (∑ i, q i * exp (-(divergence f i))) ≤ kl p q :=
  observed_order_barrier hp hq mass f pos ord

end DecisionQuotient.OrderBarrierPins
