import Std

namespace CorrelatedTemporal

def Admissible {P M X : Type} (live : P → M → X → Prop)
    (cost : P → M → X → Int) (menu : (X → Int) → Prop) (cap : Int) : Prop :=
  ∃ p, ∀ m, ∃ l, menu l ∧ ∀ x, live p m x → cost p m x + l x ≤ cap

def Matches {P Q M N X : Type} (liveA : P → M → X → Prop)
    (costA : P → M → X → Int) (liveB : Q → N → X → Prop)
    (costB : Q → N → X → Int) (delta : Int) : Prop :=
  ∀ q, ∃ p, ∀ m, ∃ n, ∀ x, liveA p m x →
    liveB q n x ∧ costA p m x ≤ costB q n x + delta

def UniversalGap {P Q M N X : Type} (liveA : P → M → X → Prop)
    (costA : P → M → X → Int) (liveB : Q → N → X → Prop)
    (costB : Q → N → X → Int) (delta : Int) : Prop :=
  ∀ menu cap, Admissible liveB costB menu cap →
    Admissible liveA costA menu (cap + delta)

theorem private_matching_sufficient {P Q M N X : Type}
    (liveA : P → M → X → Prop) (costA : P → M → X → Int)
    (liveB : Q → N → X → Prop) (costB : Q → N → X → Int)
    (delta : Int) (h : Matches liveA costA liveB costB delta) :
    UniversalGap liveA costA liveB costB delta := by
  intro menu cap hb
  obtain ⟨q,hq⟩ := hb
  obtain ⟨p,hp⟩ := h q
  refine ⟨p,?_⟩
  intro m
  obtain ⟨n,hn⟩ := hp m
  obtain ⟨l,hl,hr⟩ := hq n
  refine ⟨l,hl,?_⟩
  intro x hx
  obtain ⟨hy,hc⟩ := hn x hx
  have hh := hr x hy
  omega

theorem private_matching_necessary {P Q M N X : Type}
    (liveA : P → M → X → Prop) (costA : P → M → X → Int)
    (liveB : Q → N → X → Prop) (costB : Q → N → X → Int)
    (delta floor : Int)
    (low : ∀ p m x, liveA p m x → floor + delta < costA p m x)
    (h : UniversalGap liveA costA liveB costB delta) :
    Matches liveA costA liveB costB delta := by
  classical
  intro q
  let losses : N → X → Int := fun n x =>
    if liveB q n x then - costB q n x else -floor
  let menu : (X → Int) → Prop := fun l => ∃ n, l = losses n
  have hb : Admissible liveB costB menu 0 := by
    refine ⟨q,?_⟩
    intro n
    refine ⟨losses n,⟨n,rfl⟩,?_⟩
    intro x hx
    simp only [losses,if_pos hx]
    omega
  obtain ⟨p,hp⟩ := h menu 0 hb
  refine ⟨p,?_⟩
  intro m
  obtain ⟨l,hl,hr⟩ := hp m
  change ∃ n, l = losses n at hl
  obtain ⟨n,he⟩ := hl
  refine ⟨n,?_⟩
  intro x hx
  have hh := hr x hx
  rw [he] at hh
  by_cases hy : liveB q n x
  · refine ⟨hy,?_⟩
    simp only [losses,if_pos hy] at hh
    omega
  · simp only [losses,if_neg hy] at hh
    have hz := low p m x hx
    omega

theorem private_gap_iff {P Q M N X : Type}
    (liveA : P → M → X → Prop) (costA : P → M → X → Int)
    (liveB : Q → N → X → Prop) (costB : Q → N → X → Int)
    (delta floor : Int)
    (low : ∀ p m x, liveA p m x → floor + delta < costA p m x) :
    UniversalGap liveA costA liveB costB delta ↔
      Matches liveA costA liveB costB delta := by
  constructor
  · exact private_matching_necessary liveA costA liveB costB delta floor low
  · exact private_matching_sufficient liveA costA liveB costB delta

theorem distributed_decoder_iff {X C U V Y : Type} [Inhabited Y]
    (side : X → C) (msg1 : X → U) (msg2 : X → V) (out : X → Y) :
    (∀ x y, side x = side y → msg1 x = msg1 y → msg2 x = msg2 y → out x = out y) ↔
      ∃ dec : C → U → V → Y, ∀ x, dec (side x) (msg1 x) (msg2 x) = out x := by
  constructor
  · intro h
    classical
    let dec : C → U → V → Y := fun c u v =>
      if hex : ∃ x, side x = c ∧ msg1 x = u ∧ msg2 x = v then
        out (Classical.choose hex)
      else default
    refine ⟨dec,?_⟩
    intro x
    have hex : ∃ y, side y = side x ∧ msg1 y = msg1 x ∧ msg2 y = msg2 x :=
      ⟨x,rfl,rfl,rfl⟩
    simp only [dec,dif_pos hex]
    exact h _ _ (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.1 (Classical.choose_spec hex).2.2
  · intro h
    obtain ⟨dec,hd⟩ := h
    intro x y hc hu hv
    calc
      out x = dec (side x) (msg1 x) (msg2 x) := (hd x).symm
      _ = dec (side y) (msg1 y) (msg2 y) := by rw [hc,hu,hv]
      _ = out y := hd y

def total {X : Type} : List (X × Int) → Int
  | [] => 0
  | a :: as => a.2 + total as

def endpoint {X : Type} (x : X) : List (X × Int) → X
  | [] => x
  | a :: as => endpoint a.1 as

def reweighted {X : Type} (p : X → Int) (x : X) :
    List (X × Int) → Int
  | [] => 0
  | a :: as => a.2 + p a.1 - p x + reweighted p a.1 as

theorem potential_telescopes {X : Type} (p : X → Int) (x : X)
    (as : List (X × Int)) :
    reweighted p x as = total as + p (endpoint x as) - p x := by
  induction as generalizing x with
  | nil => simp only [reweighted,total,endpoint]; omega
  | cons a rest ih =>
    simp only [reweighted,total,endpoint,ih]
    omega

theorem potential_path_total {X : Type} (p : X → Int) (x : X)
    (as : List (X × Int)) (initial terminal shift : Int) :
    (initial + p x - shift) + reweighted p x as +
      (terminal - p (endpoint x as)) = initial + total as + terminal - shift := by
  rw [potential_telescopes]
  omega

theorem safe_clip_step (cost delta cap : Int)
    (nonnegative : 0 ≤ delta) (outside : cap < cost) : cap < cost + delta := by omega

theorem sharp_max_error {I : Type} (a b : I → Int) (lo hi eps : Int)
    (h : ∀ i, a i ≤ b i ∧ b i ≤ a i + eps)
    (al : ∀ i, a i ≤ lo) (ah : ∃ i, a i = lo)
    (bl : ∀ i, b i ≤ hi) (bh : ∃ i, b i = hi) :
    lo ≤ hi ∧ hi ≤ lo + eps := by
  obtain ⟨i,hi0⟩ := ah
  obtain ⟨j,hj⟩ := bh
  have h1 := (h i).1
  have h2 := bl i
  have h3 := (h j).2
  have h4 := al j
  omega

inductive Walk {X : Type} (edge : X → X → Prop) : X → X → Prop
  | nil (x : X) : Walk edge x x
  | cons {x y z : X} : edge x y → Walk edge y z → Walk edge x z

theorem cut_invariant {X : Type} (edge : X → X → Prop) (mark : X → Bool)
    (closed : ∀ x y, edge x y → mark x = mark y)
    {x y : X} (path : Walk edge x y) : mark x = mark y := by
  induction path with
  | nil x => rfl
  | @cons x y z he tail ih => exact (closed x y he).trans ih

theorem cut_not_connected {X : Type} (edge : X → X → Prop) (mark : X → Bool)
    (closed : ∀ x y, edge x y → mark x = mark y)
    (x y : X) (different : mark x ≠ mark y) : ¬ Walk edge x y := by
  intro h
  exact different (cut_invariant edge mark closed h)

theorem strict_crossing_lower (a b e : Nat) (strict : 2*a < b+e) :
    4*a+2 ≤ 2*b+2*e := by omega

end CorrelatedTemporal

