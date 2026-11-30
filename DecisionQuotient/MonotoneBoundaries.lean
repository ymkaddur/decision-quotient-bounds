import Std

namespace MonotoneBoundaries

def Antitone {X : Type} (le : X → X → Prop) (v : X → Int) : Prop :=
  ∀ x y, le x y → v y ≤ v x

def Bounded {I X : Type} (live : I → X → Prop) (cost : I → X → Int)
    (i : I) (v : X → Int) (cap : Int) : Prop :=
  ∀ x, live i x → cost i x + v x ≤ cap

def Matches {I J X : Type} (le : X → X → Prop)
    (liveA : I → X → Prop) (costA : I → X → Int)
    (liveB : J → X → Prop) (costB : J → X → Int) : Prop :=
  ∀ j, ∃ i, ∀ x, liveA i x →
    ∃ y, liveB j y ∧ le y x ∧ costA i x ≤ costB j y

def Refines {I J X : Type} (le : X → X → Prop)
    (liveA : I → X → Prop) (costA : I → X → Int)
    (liveB : J → X → Prop) (costB : J → X → Int) : Prop :=
  ∀ v, Antitone le v → ∀ cap,
    (∃ j, Bounded liveB costB j v cap) →
    ∃ i, Bounded liveA costA i v cap

theorem matching_sufficient {I J X : Type} (le : X → X → Prop)
    (liveA : I → X → Prop) (costA : I → X → Int)
    (liveB : J → X → Prop) (costB : J → X → Int)
    (h : Matches le liveA costA liveB costB) :
    Refines le liveA costA liveB costB := by
  intro v hv cap hb
  obtain ⟨j,hj⟩ := hb
  obtain ⟨i,hi⟩ := h j
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy,hc⟩ := hi x hx
  have ha := hv y x hxy
  have hh := hj y hy
  omega

theorem matching_necessary {I J X : Type} (le : X → X → Prop)
    (liveA : I → X → Prop) (costA : I → X → Int)
    (liveB : J → X → Prop) (costB : J → X → Int)
    (floor : Int) (env : J → X → Int)
    (refl : ∀ x, le x x)
    (low : ∀ i x, liveA i x → floor < costA i x)
    (mono : ∀ j x y, le x y → env j x ≤ env j y)
    (sharp : ∀ j x,
      (∀ y, liveB j y → le y x → costB j y ≤ env j x) ∧
      (env j x = floor ∨ ∃ y, liveB j y ∧ le y x ∧ costB j y = env j x))
    (h : Refines le liveA costA liveB costB) :
    Matches le liveA costA liveB costB := by
  intro j
  let v : X → Int := fun x => - env j x
  have hv : Antitone le v := by
    intro x y he
    have hh := mono j x y he
    change - env j y ≤ - env j x
    omega
  have hj : Bounded liveB costB j v 0 := by
    intro x hx
    have hh := (sharp j x).1 x hx (refl x)
    change costB j x + (- env j x) ≤ 0
    omega
  obtain ⟨i,hi⟩ := h v hv 0 ⟨j,hj⟩
  refine ⟨i,?_⟩
  intro x hx
  have hb := hi x hx
  change costA i x + (- env j x) ≤ 0 at hb
  rcases (sharp j x).2 with hf | he
  · have hl := low i x hx
    omega
  · obtain ⟨y,hy,hxy,hc⟩ := he
    refine ⟨y,hy,hxy,?_⟩
    omega

theorem substitution_iff {I J X : Type} (le : X → X → Prop)
    (liveA : I → X → Prop) (costA : I → X → Int)
    (liveB : J → X → Prop) (costB : J → X → Int)
    (floor : Int) (env : J → X → Int)
    (refl : ∀ x, le x x)
    (low : ∀ i x, liveA i x → floor < costA i x)
    (mono : ∀ j x y, le x y → env j x ≤ env j y)
    (sharp : ∀ j x,
      (∀ y, liveB j y → le y x → costB j y ≤ env j x) ∧
      (env j x = floor ∨ ∃ y, liveB j y ∧ le y x ∧ costB j y = env j x)) :
    Refines le liveA costA liveB costB ↔ Matches le liveA costA liveB costB := by
  constructor
  · exact matching_necessary le liveA costA liveB costB floor env refl low mono sharp
  · exact matching_sufficient le liveA costA liveB costB

def creditCompose (p q : Int × Int) : Int × Int :=
  (p.1 + q.1, max p.2 (p.1 + q.2))

theorem credit_associative (p q r : Int × Int) :
    creditCompose (creditCompose p q) r = creditCompose p (creditCompose q r) := by
  apply Prod.ext
  · simp [creditCompose]
    omega
  · simp only [creditCompose]
    omega

def net : List Int → Int
  | [] => 0
  | x :: xs => x + net xs

def peak : List Int → Int
  | [] => 0
  | x :: xs => max 0 (x + peak xs)

theorem peak_nonnegative (xs : List Int) : 0 ≤ peak xs := by
  cases xs with
  | nil => simp [peak]
  | cons x rest => simp only [peak]; omega

theorem trace_composition (xs ys : List Int) :
    net (xs ++ ys) = net xs + net ys ∧
      peak (xs ++ ys) = max (peak xs) (net xs + peak ys) := by
  induction xs with
  | nil =>
    change net ys = 0 + net ys ∧ peak ys = max 0 (0 + peak ys)
    constructor
    · omega
    · have h := peak_nonnegative ys
      omega
  | cons x rest ih =>
    change x + net (rest ++ ys) = (x + net rest) + net ys ∧
      max 0 (x + peak (rest ++ ys)) =
        max (max 0 (x + peak rest)) ((x + net rest) + peak ys)
    rw [ih.1, ih.2]
    constructor <;> omega

end MonotoneBoundaries

