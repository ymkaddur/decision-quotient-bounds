import Std

namespace ColdCover

/- A gap has two prices after the required runs are acquired: the cost of a new
   operation, or the cost to read its intervening pages. These independent choices
   apply only when the scratch can hold the entire resulting span. -/
def best (launch : Nat) : List Nat → Nat
  | [] => 0
  | g :: gs => min launch g + best launch gs

def priced (launch : Nat) : List Nat → List Bool → Nat
  | [], _ => 0
  | _ :: gs, [] => launch + priced launch gs []
  | g :: gs, b :: bs => (if b then g else launch) + priced launch gs bs

def choices (launch : Nat) (gs : List Nat) : List Bool :=
  gs.map (fun g => decide (g ≤ launch))

theorem lower (launch : Nat) (gs : List Nat) (bs : List Bool) :
    best launch gs ≤ priced launch gs bs := by
  induction gs generalizing bs with
  | nil => simp [best, priced]
  | cons g gs ih =>
    cases bs with
    | nil =>
      simp only [best, priced]
      exact Nat.add_le_add (Nat.min_le_left _ _) (ih [])
    | cons b bs =>
      cases b
      · simp only [best, priced, Bool.false_eq_true, if_false]
        exact Nat.add_le_add (Nat.min_le_left _ _) (ih bs)
      · simp only [best, priced, if_true]
        exact Nat.add_le_add (Nat.min_le_right _ _) (ih bs)

theorem attained (launch : Nat) (gs : List Nat) :
    priced launch gs (choices launch gs) = best launch gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [choices, List.map_cons, priced, best] at *
    by_cases h : g ≤ launch
    · simp [h, Nat.min_eq_right h, ih]
    · have h' : launch ≤ g := by omega
      simp [h, Nat.min_eq_left h', ih]

/- A witnessed debt continues along the actual hidden state. Merging worlds may
   enlarge an upper bound but cannot lower it. -/
theorem coupled_upper (a b c d : Int) :
    max (a+c) (b+d) ≤ max a b + max c d := by omega

theorem correlation_gap :
    max ((4:Int)+0) (0+4) = 4 ∧ max (4:Int) 0 + max (0:Int) 4 = 8 := by decide

end ColdCover
