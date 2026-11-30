import Std

/-! A fixed fee per read and a linear charge per skipped page. The mandatory
payload and first read are common to all policies. Each list element is the
number of cold pages strictly between two consecutive demanded pages. -/

namespace CausalCover

inductive Choice where
  | bridge
  | split
  deriving DecidableEq

def charge (rate fee gap : Nat) : Choice → Nat
  | .bridge => rate * gap
  | .split => fee

def bestChoice (rate fee gap : Nat) : Choice :=
  if rate * gap ≤ fee then .bridge else .split

def extra (rate fee : Nat) (policy : Nat → Choice) : List Nat → Nat
  | [] => 0
  | d :: ds => charge rate fee d (policy 0) +
      extra rate fee (fun i => policy (i+1)) ds

def lower (rate fee : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => min (rate*d) fee + lower rate fee ds

theorem choose_eq_min (rate fee gap : Nat) :
    charge rate fee gap (bestChoice rate fee gap) = min (rate*gap) fee := by
  by_cases h : rate*gap ≤ fee
  · simp [bestChoice, charge, h, Nat.min_eq_left h]
  · have h' : fee ≤ rate*gap := by omega
    simp [bestChoice, charge, h, Nat.min_eq_right h']

theorem lower_bound (rate fee : Nat) (gaps : List Nat) (policy : Nat → Choice) :
    lower rate fee gaps ≤ extra rate fee policy gaps := by
  induction gaps generalizing policy with
  | nil => simp [lower, extra]
  | cons d ds ih =>
    have hd : min (rate*d) fee ≤ charge rate fee d (policy 0) := by
      cases policy 0 with
      | bridge => exact Nat.min_le_left _ _
      | split => exact Nat.min_le_right _ _
    exact Nat.add_le_add hd (ih (fun i => policy (i+1)))

theorem attainable (rate fee : Nat) (gaps : List Nat) :
    ∃ policy : Nat → Choice, extra rate fee policy gaps = lower rate fee gaps := by
  induction gaps with
  | nil => exact ⟨fun _ => .split, rfl⟩
  | cons d ds ih =>
    obtain ⟨tail, ht⟩ := ih
    let p : Nat → Choice
      | 0 => bestChoice rate fee d
      | i+1 => tail i
    refine ⟨p, ?_⟩
    change charge rate fee d (bestChoice rate fee d) + extra rate fee tail ds = _
    rw [choose_eq_min, ht]
    rfl

theorem composed_lower_bound (mandatory rate fee : Nat) (gaps : List Nat)
    (policy : Nat → Choice) :
    mandatory + fee + lower rate fee gaps ≤ mandatory + fee + extra rate fee policy gaps :=
  Nat.add_le_add_left (lower_bound rate fee gaps policy) _

/-- A previously charged group of confirmed decisions has an additive budget.
Fixed costs or capacity shared across groups must first be attributed once. -/
theorem compose_confirmed_budget (price c1 c2 g1 g2 : Nat)
    (h1 : c1 ≤ price*g1) (h2 : c2 ≤ price*g2) :
    c1+c2 ≤ price*(g1+g2) := by
  simpa [Nat.mul_add] using Nat.add_le_add h1 h2

end CausalCover
