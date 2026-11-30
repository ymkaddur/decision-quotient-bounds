import Std

namespace MutableMemory

def Refines {X A B : Type} (p : X → A) (q : X → B) : Prop :=
  ∀ x y, p x = p y → q x = q y

def StepValid {X M S Y N : Type} (p : X → M) (s : X → S)
    (f : X → Y) (q : X → N) : Prop :=
  ∀ x y, p x = p y → s x = s y → f x = f y ∧ q x = q y

theorem transition_iff {X M S Y N : Type} [Inhabited Y] [Inhabited N]
    (p : X → M) (s : X → S) (f : X → Y) (q : X → N) :
    StepValid p s f q ↔
      ∃ run : M → S → Y × N, ∀ x, run (p x) (s x) = (f x, q x) := by
  constructor
  · intro h
    classical
    let run : M → S → Y × N := fun m a =>
      if hex : ∃ z, p z = m ∧ s z = a then
        (f (Classical.choose hex), q (Classical.choose hex))
      else (default, default)
    refine ⟨run, ?_⟩
    intro x
    have hex : ∃ z, p z = p x ∧ s z = s x := ⟨x, rfl, rfl⟩
    simp only [run, dif_pos hex]
    have hh := h (Classical.choose hex) x (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2
    rw [hh.1, hh.2]
  · intro h
    rcases h with ⟨run, hr⟩
    intro x y hp hs
    have he : (f x,q x) = (f y,q y) := calc
      (f x,q x) = run (p x) (s x) := (hr x).symm
      _ = run (p y) (s y) := by rw [hp,hs]
      _ = (f y,q y) := hr y
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem transition_monotone {X M M' S Y N N' : Type}
    (p : X → M) (p' : X → M') (s : X → S) (f : X → Y)
    (q : X → N) (q' : X → N')
    (hp : Refines p' p) (hq : Refines q q') (h : StepValid p s f q) :
    StepValid p' s f q' := by
  intro x y he hs
  have hh := h x y (hp x y he) hs
  exact ⟨hh.1, hq x y hh.2⟩

theorem nested_two_stage {X M N K S T Y Z : Type}
    (p : X → M) (q : X → N) (r : X → K)
    (s : X → S) (t : X → T) (f : X → Y) (g : X → Z)
    (h0 : StepValid p s f q) (h1 : StepValid q t g r)
    (nested : Refines t s) : StepValid p t g r := by
  intro x y hp ht
  exact h1 x y (h0 x y hp (nested x y ht)).2 ht

theorem relay_pair_left (a b s : Bool) :
    ((a && s), (a || s)) = ((b && s), (b || s)) → a = b := by
  cases a <;> cases b <;> cases s <;> decide

theorem backward_eq (x y : Nat → Bool) (n : Nat) :
    x n = y n →
    (∀ i, i < n → x (i+1) = y (i+1) → x i = y i) →
    ∀ i, i ≤ n → x i = y i := by
  induction n with
  | zero =>
    intro h _ i hi
    have he : i = 0 := by omega
    simpa [he] using h
  | succ n ih =>
    intro h step i hi
    by_cases he : i = n+1
    · simpa [he] using h
    · exact ih (step n (by omega) h) (fun j hj => step j (by omega)) i (by omega)

theorem relay_static_distinguishes {X M : Type} (b : X → Nat → Bool)
    (enc : X → M) (n : Nat) (x y : X)
    (terminal : enc x = enc y → b x n = b y n)
    (step : ∀ i, i < n → enc x = enc y → b x (i+1) = b y (i+1) →
      ((b x i && b x (i+1)), (b x i || b x (i+1))) =
      ((b y i && b y (i+1)), (b y i || b y (i+1))))
    (he : enc x = enc y) :
    ∀ i, i ≤ n → b x i = b y i := by
  apply backward_eq (b x) (b y) n (terminal he)
  intro i hi hs
  apply relay_pair_left (b x i) (b y i) (b y (i+1))
  simpa only [hs] using step i hi he hs

theorem suffix_dominance {X : Type} (p q r : X → Nat)
    (h : ∀ x, p x ≤ q x) : ∀ x, p x + r x ≤ q x + r x := by
  intro x
  exact Nat.add_le_add_right (h x) (r x)

def exactCost : List (Nat × Nat) → Nat
  | [] => 0
  | p :: xs => p.1 + exactCost xs

def roundedCost : List (Nat × Nat) → Nat
  | [] => 0
  | p :: xs => p.2 + roundedCost xs

theorem rounding_bound (xs : List (Nat × Nat)) (delta : Nat)
    (h : ∀ p ∈ xs, p.2 ≤ p.1 ∧ p.1 ≤ p.2 + delta) :
    roundedCost xs ≤ exactCost xs ∧
      exactCost xs ≤ roundedCost xs + xs.length * delta := by
  induction xs with
  | nil => simp [exactCost, roundedCost]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, q.2 ≤ q.1 ∧ q.1 ≤ q.2 + delta := by
      intro q hq
      exact h q (by simp [hq])
    have hh := ih ht
    simp only [exactCost, roundedCost, List.length_cons, Nat.succ_mul]
    constructor <;> omega

def isum : List Int → Int
  | [] => 0
  | a :: xs => a + isum xs

theorem sum_append (xs ys : List Int) : isum (xs ++ ys) = isum xs + isum ys := by
  induction xs with
  | nil => simp [isum]
  | cons a xs ih => simp only [List.cons_append,isum,ih]; omega

theorem sum_map_mul (a : Int) (xs : List Int) :
    isum (xs.map (fun x => a*x)) = a * isum xs := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp [isum, ih, Int.mul_add]

def expand : List (Int × Int) → List Int
  | [] => [1]
  | p :: xs =>
    (expand xs).map (fun c => p.1*c) ++ (expand xs).map (fun c => p.2*c)

def factored : List (Int × Int) → Int
  | [] => 1
  | p :: xs => (p.1+p.2)*factored xs

theorem expand_exact (xs : List (Int × Int)) :
    isum (expand xs) = factored xs := by
  induction xs with
  | nil => simp [expand,isum,factored]
  | cons p xs ih =>
    simp only [expand,factored,sum_append,sum_map_mul,ih,Int.add_mul]

theorem hidden_interaction (a b c d : Int) :
    (a+b+c+d = (a+1)+(b-1)+(c-1)+(d+1)) ∧
    (b+d = (b-1)+(d+1)) ∧ (c+d = (c-1)+(d+1)) ∧ d ≠ d+1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

def bn (a : Bool) : Nat := if a then 1 else 0
def corr (u v h e : Bool) : Nat := bn (Bool.xor (u && v) (e && h))

theorem light_correction (u v h a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = false →
    corr u v h a + corr (!u) v h b + corr u (!v) h c + corr (!u) (!v) h d
      ≤ 1 + 2 * bn h := by
  cases u <;> cases v <;> cases h <;> cases a <;> cases b <;>
    cases c <;> cases d <;> decide

def xorColumn {X : Type} (rows : List (X → Bool)) (x : X) : Bool :=
  match rows with
  | [] => false
  | r :: rs => Bool.xor (r x) (xorColumn rs x)

theorem xor_column_witness {X : Type} (rows : List (X → Bool)) (x : X) :
    xorColumn rows x = true → ∃ r ∈ rows, r x = true := by
  induction rows with
  | nil => simp [xorColumn]
  | cons r rs ih =>
    intro h
    cases he : r x with
    | false =>
      have ht : xorColumn rs x = true := by simpa [xorColumn, he] using h
      rcases ih ht with ⟨z,hz,hv⟩
      exact ⟨z,by simp [hz],hv⟩
    | true => exact ⟨r,by simp,he⟩

end MutableMemory

