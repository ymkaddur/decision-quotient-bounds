import Mathlib

/-!
# Replacing a decision by cheap producers: the correlation lower bound

A decision `f : X → ℝ` (usually `±1`-valued) is *represented with margin* by producers
`h_i : X → ℝ` and weights `w_i` when `f x · Σ_i w_i h_i(x) ≥ 1` at every input. If every
producer of the available class has small correlation with the decision under some probability
distribution `μ` on the inputs, any such representation must carry a large total weight. This is
the discriminator lemma of Hajnal, Maass, Pudlák, Szegedy and Turán (1993), stated for finite
input sets.

* `discriminator`: `1 ≤ Σ_i |w_i| · |E_μ[f h_i]|`.
* `total_weight_ge`: if every producer has correlation at most `ε`, then `Σ |w_i| ≥ 1 / ε`.
* `count_ge`: with weights bounded by `W`, at least `1 / (ε W)` producers are needed.
* `parity_not_dictators` (example): the two-bit parity `x₀ x₁` has zero correlation with
  `1`, `x₀` and `x₁` under the uniform distribution, so no weighted sum of them represents it
  with margin.
-/

namespace DiscriminatorBound

open Finset

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- The correlation `E_μ[f h]` of a decision and a producer. -/
def corr (μ f h : X → ℝ) : ℝ := ∑ x, μ x * f x * h x

/-- **Discriminator lemma.** A margin-one representation of `f` by weighted producers forces
`Σ_i |w_i| · |E_μ[f h_i]| ≥ 1` for every probability distribution `μ`. -/
theorem discriminator (μ f : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (w : ι → ℝ) (h : ι → X → ℝ) (hmargin : ∀ x, 1 ≤ f x * ∑ i, w i * h i x) :
    1 ≤ ∑ i, |w i| * |corr μ f (h i)| := by
  calc (1 : ℝ) = ∑ x, μ x * 1 := by simp [hμ1]
    _ ≤ ∑ x, μ x * (f x * ∑ i, w i * h i x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmargin x) (hμ x)
    _ = ∑ i, w i * corr μ f (h i) := by
        simp only [corr, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ i, |w i * corr μ f (h i)| := sum_le_sum fun i _ => le_abs_self _
    _ = ∑ i, |w i| * |corr μ f (h i)| := by simp [abs_mul]

/-- **Total weight.** If every producer has correlation at most `ε > 0` with the decision, a
margin-one representation has total weight at least `1 / ε`. -/
theorem total_weight_ge (μ f : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (w : ι → ℝ) (h : ι → X → ℝ) (hmargin : ∀ x, 1 ≤ f x * ∑ i, w i * h i x)
    {ε : ℝ} (hε : 0 < ε) (hcorr : ∀ i, |corr μ f (h i)| ≤ ε) :
    1 / ε ≤ ∑ i, |w i| := by
  have h1 := discriminator μ f hμ hμ1 w h hmargin
  have h2 : ∑ i, |w i| * |corr μ f (h i)| ≤ (∑ i, |w i|) * ε := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcorr i) (abs_nonneg _)
  rw [div_le_iff₀ hε]
  linarith

/-- **Number of producers.** With weights bounded by `W > 0`, at least `1 / (ε W)` producers
are needed. -/
theorem count_ge (μ f : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (w : ι → ℝ) (h : ι → X → ℝ) (hmargin : ∀ x, 1 ≤ f x * ∑ i, w i * h i x)
    {ε W : ℝ} (hε : 0 < ε) (hW : 0 < W) (hw : ∀ i, |w i| ≤ W)
    (hcorr : ∀ i, |corr μ f (h i)| ≤ ε) :
    1 / (ε * W) ≤ Fintype.card ι := by
  have h1 := total_weight_ge μ f hμ hμ1 w h hmargin hε hcorr
  have h2 : ∑ i, |w i| ≤ Fintype.card ι * W := by
    calc ∑ i, |w i| ≤ ∑ _i : ι, W := sum_le_sum fun i _ => hw i
      _ = Fintype.card ι * W := by simp [card_univ]
  rw [div_le_iff₀ (mul_pos hε hW)]
  rw [div_le_iff₀ hε] at h1
  nlinarith

/-- First coordinate of the four points of `{±1}²`. -/
def xa : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

/-- Second coordinate of the four points of `{±1}²`. -/
def xb : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

/-- **Example.** The parity `x₀x₁` of two `±1` bits is not represented with margin by any
weighted sum of the constant `1` and the two dictators `x₀`, `x₁`: each has correlation `0`
with it under the uniform distribution. -/
theorem parity_not_dictators (w : Fin 3 → ℝ) :
    ¬ ∀ k : Fin 4, 1 ≤ (xa k * xb k) * (w 0 * 1 + w 1 * xa k + w 2 * xb k) := by
  intro hm
  let μ : Fin 4 → ℝ := fun _ => 1 / 4
  let f : Fin 4 → ℝ := fun k => xa k * xb k
  let h : Fin 3 → Fin 4 → ℝ := ![fun _ => 1, xa, xb]
  have hmargin : ∀ k, 1 ≤ f k * ∑ i, w i * h i k := by
    intro k
    have := hm k
    simpa [f, h, Fin.sum_univ_three] using this
  have hμ1 : ∑ x, μ x = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have key := discriminator μ f (fun _ => by norm_num [μ]) hμ1 w h hmargin
  have hc : ∀ i, corr μ f (h i) = 0 := by
    intro i
    fin_cases i <;> norm_num [corr, μ, f, h, xa, xb, Fin.sum_univ_four]
  rw [Finset.sum_eq_zero (fun i _ => by rw [hc i, abs_zero, mul_zero])] at key
  norm_num at key

end DiscriminatorBound
