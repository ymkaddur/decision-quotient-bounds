import DecisionQuotient.SoftmaxKL

/-!
# Forward relative entropy under simultaneous order constraints

An edge runs from the coordinate constrained below to the coordinate constrained above.
A nonnegative flow supported on ties can certify the optimality of a pooled distribution.
All occurrences of relative entropy below concern strictly positive coordinates.
-/

namespace DecisionQuotient.OrderBarrier

open Finset Real
variable {n : ℕ}

def divergence (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, f i j) - ∑ j, f j i

theorem divergence_pairing (f : Fin n → Fin n → ℝ) (h : Fin n → ℝ) :
    ∑ i, divergence f i * h i = ∑ i, ∑ j, f i j * (h i - h j) := by
  simp only [divergence, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => f j i * h i)]

theorem kl_nonnegative {r q : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hq : ∀ i, 0 < q i)
    (hm : ∑ i, q i = ∑ i, r i) : 0 ≤ kl r q := by
  have hs : ∀ i, r i - q i ≤ r i * log (r i / q i) := by
    intro i
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hr i))) (hr i).le
    rw [Real.log_div (hq i).ne' (hr i).ne'] at h
    rw [Real.log_div (hr i).ne' (hq i).ne']
    have hd : r i * (q i / r i - 1) = q i - r i := by field_simp [(hr i).ne']
    linarith only [h, hd, mul_sub (r i) (log (r i)) (log (q i)),
      mul_sub (r i) (log (q i)) (log (r i))]
  have h := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hs i
  simpa [kl, Finset.sum_sub_distrib, hm] using h

/-- The excess over the Pythagorean terms is the mass flowing across log gaps. -/
theorem order_gap_identity {p r q : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hr : ∀ i, 0 < r i) (hq : ∀ i, 0 < q i) (f : Fin n → Fin n → ℝ)
    (balance : ∀ i, p i - r i = divergence f i)
    (ties : ∀ i j, f i j = 0 ∨ r i = r j) :
    kl p q - kl p r - kl r q = ∑ i, ∑ j, f i j * (log (q j) - log (q i)) := by
  calc
    kl p q - kl p r - kl r q =
        ∑ i, (p i - r i) * (log (r i) - log (q i)) := by
      unfold kl
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hp i).ne' (hr i).ne',
        Real.log_div (hr i).ne' (hq i).ne']
      ring
    _ = ∑ i, ∑ j, f i j * ((log (r i) - log (q i)) - (log (r j) - log (q j))) := by
      simp_rw [balance]
      exact divergence_pairing f _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases ties i j with hz | ht
      · simp [hz]
      · rw [ht]
        ring

/-- A rational flow suffices to certify the optimizer when the inputs are rational. -/
theorem order_barrier {p r q : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hr : ∀ i, 0 < r i) (hq : ∀ i, 0 < q i) (hm : ∑ i, q i = ∑ i, r i)
    (f : Fin n → Fin n → ℝ) (nn : ∀ i j, 0 ≤ f i j)
    (balance : ∀ i, p i - r i = divergence f i)
    (ties : ∀ i j, f i j = 0 ∨ r i = r j)
    (order : ∀ i j, 0 < f i j → q i ≤ q j) :
    kl p r + kl r q ≤ kl p q ∧ kl p r ≤ kl p q := by
  have h := order_gap_identity hp hr hq f balance ties
  have hsum : 0 ≤ ∑ i, ∑ j, f i j * (log (q j) - log (q i)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases (nn i j).eq_or_lt with he | hl
    · simp [← he]
    · exact mul_nonneg hl.le (sub_nonneg.mpr (Real.log_le_log (hq i) (order i j hl)))
  have hkl := kl_nonnegative hr hq hm
  constructor <;> linarith

noncomputable def pool (p : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  if k = i ∨ k = j then (p i + p j) / 2 else p k

def edge (i j : Fin n) (w : ℝ) (a b : Fin n) : ℝ :=
  if a = i ∧ b = j then w else 0

theorem divergence_edge (i j k : Fin n) (w : ℝ) :
    divergence (edge i j w) k = (if k = i then w else 0) - (if k = j then w else 0) := by
  classical
  simp only [divergence, edge, ite_and]
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]

theorem pair_balance (p : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j) (k : Fin n) :
    p k - pool p i j k = divergence (edge i j ((p i - p j) / 2)) k := by
  rw [divergence_edge]
  by_cases hi : k = i
  · subst k
    simp [pool, hne]
    ring
  by_cases hj : k = j
  · subst k
    simp [pool, Ne.symm hne]
    ring
  simp [pool, hi, hj]

theorem pool_mass (p : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j) :
    ∑ k, pool p i j k = ∑ k, p k := by
  have h := divergence_pairing (edge i j ((p i - p j) / 2)) (fun _ => 1)
  simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h
  simp_rw [← pair_balance p hne] at h
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- For one reversed comparison the arithmetic mean on its two endpoints attains
the minimum, with all other coordinates of the original distribution preserved. -/
theorem pair_minimum {p q : Fin n → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    {i j : Fin n} (hne : i ≠ j) (hprior : p j ≤ p i) (hrev : q i ≤ q j)
    (hm : ∑ k, q k = ∑ k, p k) : kl p (pool p i j) ≤ kl p q := by
  have hr : ∀ k, 0 < pool p i j k := by
    intro k
    unfold pool
    split
    · positivity [hp i, hp j]
    · exact hp k
  apply (order_barrier hp hr hq (hm.trans (pool_mass p hne).symm)
    (edge i j ((p i - p j) / 2)) ?_ (pair_balance p hne) ?_ ?_).2
  · intro a b
    unfold edge
    split <;> linarith
  · intro a b
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inr (by simp [pool])
    · exact Or.inl (by simp [edge, h])
  · intro a b hf
    by_cases h : a = i ∧ b = j
    · simpa [h.1, h.2] using hrev
    · simp [edge, h] at hf

end DecisionQuotient.OrderBarrier
