import Std

namespace CausalComposition

def Conflicts {X I S Y : Type} (side : I → X → S) (out : I → X → Y)
    (x y : X) : Prop :=
  ∃ i, side i x = side i y ∧ out i x ≠ out i y

def Valid {X I S Y M : Type} (enc : X → M) (side : I → X → S)
    (out : I → X → Y) : Prop :=
  ∀ i x y, enc x = enc y → side i x = side i y → out i x = out i y

theorem color_iff {X I S Y M : Type} (enc : X → M)
    (side : I → X → S) (out : I → X → Y) :
    Valid enc side out ↔ ∀ x y, Conflicts side out x y → enc x ≠ enc y := by
  constructor
  · intro h x y hc he
    rcases hc with ⟨i, hs, ho⟩
    exact ho (h i x y he hs)
  · intro h i x y he hs
    classical
    by_cases ho : out i x = out i y
    · exact ho
    · exact False.elim (h x y ⟨i, hs, ho⟩ he)

theorem decoding_iff {X I S Y M : Type} [Inhabited Y] (enc : X → M)
    (side : I → X → S) (out : I → X → Y) :
    (∃ dec : I → M → S → Y, ∀ i x, dec i (enc x) (side i x) = out i x)
      ↔ Valid enc side out := by
  constructor
  · intro h
    rcases h with ⟨dec, hd⟩
    intro i x y hm hs
    calc
      out i x = dec i (enc x) (side i x) := (hd i x).symm
      _ = dec i (enc y) (side i y) := by rw [hm, hs]
      _ = out i y := hd i y
  · intro h
    classical
    let dec : I → M → S → Y := fun i m s =>
      if h : ∃ z, enc z = m ∧ side i z = s then out i (Classical.choose h)
      else default
    refine ⟨dec, ?_⟩
    intro i x
    have hex : ∃ z, enc z = enc x ∧ side i z = side i x := ⟨x, rfl, rfl⟩
    simp only [dec, dif_pos hex]
    exact h i (Classical.choose hex) x (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2

theorem unavailable_producer {X I S Y P M : Type} (p : X → P)
    (c : P → M) (side : I → X → S) (out : I → X → Y)
    (x y : X) (hp : p x = p y) (hc : Conflicts side out x y) :
    ¬ Valid (fun z => c (p z)) side out := by
  intro h
  rcases hc with ⟨i, hs, ho⟩
  exact ho (h i x y (congrArg c hp) hs)

theorem clique_requires_distinct {X I S Y M : Type}
    (enc : X → M) (side : I → X → S) (out : I → X → Y)
    (h : Valid enc side out) (clique : ∀ x y, x ≠ y → Conflicts side out x y) :
    Function.Injective enc := by
  intro x y he
  classical
  by_cases hxy : x = y
  · exact hxy
  · exact False.elim ((color_iff enc side out).mp h x y (clique x y hxy) he)

theorem nested_pair_conflict {X S0 S1 Y0 Y1 : Type}
    (s0 : X → S0) (s1 : X → S1) (f0 : X → Y0) (f1 : X → Y1)
    (refines : ∀ x y, s1 x = s1 y → s0 x = s0 y) (x y : X) :
    ((s0 x = s0 y ∧ f0 x ≠ f0 y) ∨ (s1 x = s1 y ∧ f1 x ≠ f1 y)) ↔
      (s0 x = s0 y ∧ (f0 x ≠ f0 y ∨
        (f0 x = f0 y ∧ s1 x = s1 y ∧ f1 x ≠ f1 y))) := by
  classical
  constructor
  · intro h
    rcases h with ⟨hs, hf⟩ | ⟨hs, hf⟩
    · exact ⟨hs, Or.inl hf⟩
    · refine ⟨refines x y hs, ?_⟩
      by_cases h0 : f0 x = f0 y
      · exact Or.inr ⟨h0, hs, hf⟩
      · exact Or.inl h0
  · intro h
    rcases h with ⟨hs, hf | ⟨_, hs1, hf1⟩⟩
    · exact Or.inl ⟨hs, hf⟩
    · exact Or.inr ⟨hs1, hf1⟩

def relu (a : Int) : Int := if 0 ≤ a then a else 0

theorem relu_difference (a : Int) : relu a - relu (-a) = a := by
  unfold relu
  split <;> split <;> omega

theorem relu_pair (g u : Int) :
    relu g * u + relu (-g) * (-u) = g * u := by
  have h := congrArg (fun z : Int => z * u) (relu_difference g)
  simp only [Int.sub_mul, Int.mul_neg] at h ⊢
  omega

theorem orbit_direct (a b q r : Int) :
    2 * (q*a+r*b) = (q+r)*(a+b)+(q-r)*(a-b) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  omega

theorem orbit_orientation_needed (a b : Int) (h : a ≠ b) :
    a-b ≠ b-a := by
  omega

end CausalComposition

