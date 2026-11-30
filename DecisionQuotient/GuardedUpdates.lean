import Std

namespace GuardedUpdates

def Agrees {X I : Type} (tests : I → X → Int) (x y : X) : Prop :=
  ∀ i, tests i x = tests i y

def combination {X I : Type} (tests : I → X → Int) (x : X) :
    List (I × Int) → Int
  | [] => 0
  | p :: ps => p.2 * tests p.1 x + combination tests x ps

theorem combination_agrees {X I : Type} (tests : I → X → Int)
    (x y : X) (h : Agrees tests x y) (ps : List (I × Int)) :
    combination tests x ps = combination tests y ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [combination,h p.1,ih]

theorem closed_tests {X Y I J : Type} (before : I → X → Int)
    (after : J → Y → Int) (step : X → Y)
    (pull : J → List (I × Int))
    (law : ∀ j x, after j (step x) = combination before x (pull j))
    {x y : X} (h : Agrees before x y) :
    Agrees after (step x) (step y) := by
  intro j
  rw [law,law]
  exact combination_agrees before x y h (pull j)

theorem feedback_factor_iff {X R C D Y : Type} [Inhabited Y]
    (resident : X → R) (receipt : X → C) (acquire : X → D) (target : X → Y) :
    (∀ x y, resident x = resident y → receipt x = receipt y →
      acquire x = acquire y → target x = target y) ↔
      ∃ f : R → C → D → Y, ∀ x, f (resident x) (receipt x) (acquire x) = target x := by
  constructor
  · intro h
    classical
    let f : R → C → D → Y := fun r c d =>
      if hex : ∃ x, resident x = r ∧ receipt x = c ∧ acquire x = d then
        target (Classical.choose hex)
      else default
    refine ⟨f,?_⟩
    intro x
    have hex : ∃ y, resident y = resident x ∧ receipt y = receipt x ∧ acquire y = acquire x :=
      ⟨x,rfl,rfl,rfl⟩
    simp only [f,dif_pos hex]
    exact h _ _ (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.1 (Classical.choose_spec hex).2.2
  · intro h
    obtain ⟨f,hf⟩ := h
    intro x y hr hc hd
    calc
      target x = f (resident x) (receipt x) (acquire x) := (hf x).symm
      _ = f (resident y) (receipt y) (acquire y) := by rw [hr,hc,hd]
      _ = target y := hf y

abbrev Bits := Bool × Bool × Bool
def read0 (x : Bits) : Bool := x.1
def feedback (x : Bits) : Bool := Bool.xor x.2.1 x.2.2
def next (x : Bits) : Bits := (x.2.1,x.2.1,x.2.2)
def codeA (x : Bits) : Bool × Bool := (x.1,x.2.1)
def codeB (x : Bits) : Bool × Bool := (x.1,x.2.2)

theorem two_feedback_codes :
    (∀ x, codeA (next x) = ((codeA x).2,(codeA x).2)) ∧
    (∀ x, codeB (next x) = (Bool.xor (feedback x) (codeB x).2,(codeB x).2)) := by
  constructor
  · intro x
    rfl
  · intro x
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide

theorem intersection_fails :
    ¬ ∃ f : Bool → Bool → Bool, ∀ x, f (read0 x) (feedback x) = read0 (next x) := by
  intro h
  obtain ⟨f,hf⟩ := h
  have ha := hf (false,false,false)
  have hb := hf (false,true,true)
  change f false false = false at ha
  change f false false = true at hb
  rw [ha] at hb
  contradiction

theorem cut_degree_lower (a b extraEven extraOdd : Nat)
    (degreeDemand : 2*a ≤ b+extraEven)
    (balance : extraEven = extraOdd) :
    4*a ≤ 2*b+extraEven+extraOdd := by omega

end GuardedUpdates

