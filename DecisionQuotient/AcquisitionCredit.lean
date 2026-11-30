import Std

/-! Exact minimum prefix credit for a fixed, causally chosen acquisition policy.
The debts on the two edges include the verification and any rollback or fallback. -/
namespace AcquisitionCredit

inductive Policy where
  | stop
  | step (debtLeft debtRight : Int) (left right : Policy)
  deriving Repr

def reserve : Policy → Int
  | .stop => 0
  | .step p q x y => max 0 (max (p + reserve x) (q + reserve y))

def solvent : Policy → Int → Prop
  | .stop, c => 0 ≤ c
  | .step p q x y, c => 0 ≤ c ∧ solvent x (c - p) ∧ solvent y (c - q)

/-- Prefix solvency against every reachable continuation has an exact least credit. -/
theorem reserve_iff (t : Policy) (c : Int) : reserve t ≤ c ↔ solvent t c := by
  induction t generalizing c with
  | stop => rfl
  | step p q x y hx hy =>
    simp only [reserve, solvent, ← hx, ← hy]
    omega

theorem self_solvent (t : Policy) : solvent t (reserve t) :=
  (reserve_iff t _).mp (Int.le_refl _)

/-- The initial observation cannot select different actions for hidden outcomes. -/
theorem common_choice (x y : Policy) (c : Int) :
    min (reserve x) (reserve y) ≤ c ↔ solvent x c ∨ solvent y c := by
  rw [← reserve_iff, ← reserve_iff]
  omega

/-- A fully paid singleton class with nonpositive remaining debts needs no credit. -/
theorem free_last_fork (p q : Int) (hp : p ≤ 0) (hq : q ≤ 0) :
    reserve (.step p q .stop .stop) = 0 := by
  simp only [reserve]
  omega

/-- Paying a verification in one world and a fallback in the other defeats a
clairvoyant minimum computed independently in each hidden world. -/
theorem hidden_exit_gap :
    min (reserve (.step 1 0 .stop .stop)) (reserve (.step 0 1 .stop .stop)) = 1 ∧
    max (min (1 : Int) 0) (min (0 : Int) 1) = 0 := by decide

end AcquisitionCredit
