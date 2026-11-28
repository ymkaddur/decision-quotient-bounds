import DecisionQuotient.OrderBarrier

/-! An order barrier computed from the second argument of forward relative entropy. -/
namespace DecisionQuotient.OrderBarrier

open Finset Real
variable {n : ℕ} [NeZero n]

noncomputable def normalizer (q : Fin n → ℝ) (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, q i * exp (-divergence f i)

noncomputable def tilt (q : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  q i * exp (-divergence f i) / normalizer q f

theorem normalizer_pos (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (f : Fin n → Fin n → ℝ) :
    0 < normalizer q f :=
  Finset.sum_pos (fun i _ => mul_pos (hq i) (exp_pos _)) Finset.univ_nonempty

theorem tilt_positive (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (f : Fin n → Fin n → ℝ)
    (i : Fin n) : 0 < tilt q f i :=
  div_pos (mul_pos (hq i) (exp_pos _)) (normalizer_pos q hq f)

theorem tilt_mass (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (f : Fin n → Fin n → ℝ) :
    ∑ i, tilt q f i = 1 := by
  simp only [tilt, ← Finset.sum_div]
  exact div_self (normalizer_pos q hq f).ne'

/-- Exponential tilting with a directed edge flow gives a decision certificate from
the observed second argument. The unknown first argument can be any positive law. -/
theorem reverse_gap_identity {p q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (mass : ∑ i, p i = 1) (f : Fin n → Fin n → ℝ) :
    kl p q - kl p (tilt q f) =
       (∑ i, ∑ j, f i j * (p j - p i)) - log (normalizer q f) := by
  have term (i : Fin n) :
      p i * log (p i / q i) - p i * log (p i / tilt q f i) =
        -(divergence f i * p i) - p i * log (normalizer q f) := by
    rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hp i).ne' (tilt_positive q hq f i).ne']
    unfold tilt
    rw [Real.log_div (mul_pos (hq i) (exp_pos _)).ne' (normalizer_pos q hq f).ne',
      Real.log_mul (hq i).ne' (exp_pos _).ne', Real.log_exp]
    ring
  unfold kl
  rw [← Finset.sum_sub_distrib]
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, mass, one_mul,
    divergence_pairing, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem observed_order_barrier {p q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (mass : ∑ i, p i = 1) (f : Fin n → Fin n → ℝ) (nn : ∀ i j, 0 ≤ f i j)
    (order : ∀ i j, 0 < f i j → p i ≤ p j) : -log (normalizer q f) ≤ kl p q := by
  have h := reverse_gap_identity hp hq mass f
  have h0 := kl_nonnegative hp (tilt_positive q hq f) ((tilt_mass q hq f).trans mass.symm)
  have hs : 0 ≤ ∑ i, ∑ j, f i j * (p j - p i) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases (nn i j).eq_or_lt with he | hl
    · simp [← he]
    · exact mul_nonneg hl.le (sub_nonneg.mpr (order i j hl))
  linarith

theorem observed_order_attained {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) (f : Fin n → Fin n → ℝ)
    (ties : ∀ i j, f i j = 0 ∨ tilt q f i = tilt q f j) :
    kl (tilt q f) q = -log (normalizer q f) := by
  have h := reverse_gap_identity (tilt_positive q hq f) hq (tilt_mass q hq f) f
  have hs : ∀ i j, f i j * (tilt q f j - tilt q f i) = 0 := by
    intro i j
    rcases ties i j with hz | ht
    · simp [hz]
    · simp [ht]
  have hk : kl (tilt q f) (tilt q f) = 0 := by
    unfold kl
    simp [fun i => (tilt_positive q hq f i).ne']
  simpa [hs, hk] using h

end DecisionQuotient.OrderBarrier
