import Std

namespace BoundedTemporal

def Allowed {X : Type} (U : X → Int) (D : X → X → Int)
    (l : X → Int) : Prop :=
  (∀ x, 0 ≤ l x ∧ l x ≤ U x) ∧
  ∀ i j, l j ≤ l i + D i j

def Response {I S X : Type}
    (live : I → S → X → Prop) (cost : I → S → X → Int)
    (menu : (X → Int) → Prop) (i : I) (t : Int) : Prop :=
  ∀ s, ∃ l, menu l ∧ ∀ x, live i s x → cost i s x + l x ≤ t

def rawCap {X : Type} (U b : X → Int) (live : X → Bool)
    (t : Int) (x : X) : Int :=
  if live x then min (U x) (t-b x) else U x

theorem cap_shift {X : Type} (U b : X → Int) (live : X → Bool)
    (s t : Int) (h : s ≤ t) (x : X) :
    rawCap U b live t x - t ≤ rawCap U b live s x - s := by
  cases hx : live x <;> simp [rawCap,hx] <;> omega

def AttainedEnvelope {X : Type} (u : X → Int) (d : X → X → Int)
    (k : X → Int) : Prop :=
  (∀ i j, k j ≤ u i + d i j) ∧
  ∀ j, ∃ i, k j = u i + d i j

theorem envelope_valid {X : Type} (u : X → Int) (d : X → X → Int)
    (k : X → Int)
    (hu : ∀ i, 0 ≤ u i)
    (hd : ∀ i j, 0 ≤ d i j)
    (diag : ∀ i, d i i = 0)
    (tri : ∀ i j z, d i z ≤ d i j + d j z)
    (hk : AttainedEnvelope u d k) : Allowed u d k := by
  constructor
  · intro j
    obtain ⟨i,hi⟩ := hk.2 j
    have a := hu i
    have b := hd i j
    have c := hk.1 j j
    have e := diag j
    omega
  · intro i j
    obtain ⟨z,hz⟩ := hk.2 i
    have a := hk.1 z j
    have b := tri z i j
    omega

theorem envelope_greatest {X : Type} (u : X → Int) (d : X → X → Int)
    (k l : X → Int) (hk : AttainedEnvelope u d k)
    (h : Allowed u d l) : ∀ j, l j ≤ k j := by
  intro j
  obtain ⟨i,hi⟩ := hk.2 j
  have a := (h.1 i).2
  have b := h.2 i j
  omega

theorem closed_cap_comparison {X : Type} (U b : X → Int) (live : X → Bool)
    (d : X → X → Int) (k l : X → Int) (s t : Int) (hst : s ≤ t)
    (hk : AttainedEnvelope (rawCap U b live s) d k)
    (hl : Allowed U d l) (hf : ∀ x, live x = true → b x + l x ≤ t) :
    ∀ j, l j - t ≤ k j - s := by
  intro j
  obtain ⟨i,hi⟩ := hk.2 j
  have a := (hl.1 i).2
  have b0 := hl.2 i j
  have c := cap_shift U b live s t hst i
  have q : l i ≤ rawCap U b live t i := by
    cases hx : live i
    · simpa [rawCap,hx] using a
    · have h := hf i hx
      simp only [rawCap,hx,if_true]
      omega
  omega

theorem bounded_substitution_iff {I J S X : Type}
    (liveA : I → S → X → Prop) (costA : I → S → X → Int)
    (liveB : J → S → X → Prop) (costB : J → S → X → Int)
    (U : X → Int) (d : X → X → Int)
    (base : J → Int) (canonical : J → S → X → Int) (eps : Int)
    (attain : ∀ j, ∃ s x, liveB j s x ∧ costB j s x = base j)
    (admissible : ∀ j s, Allowed U d (canonical j s))
    (fits : ∀ j s x, liveB j s x → costB j s x + canonical j s x ≤ base j)
    (compare : ∀ j s t, base j ≤ t → ∀ l, Allowed U d l →
      (∀ x, liveB j s x → costB j s x + l x ≤ t) →
      ∀ x, l x - t ≤ canonical j s x - base j) :
    (∀ menu : (X → Int) → Prop, (∀ l, menu l → Allowed U d l) →
      ∀ t, (∃ j, Response liveB costB menu j t) →
      ∃ i, Response liveA costA menu i (t+eps)) ↔
    (∀ j, ∃ i, Response liveA costA
      (fun l => ∃ s, l = canonical j s) i (base j+eps)) := by
  constructor
  · intro h j
    apply h (fun l => ∃ s, l = canonical j s) ?_ (base j) ?_
    · intro l hl
      obtain ⟨s,rfl⟩ := hl
      exact admissible j s
    · refine ⟨j, ?_⟩
      intro s
      exact ⟨canonical j s, ⟨s,rfl⟩, fits j s⟩
  · intro h menu hm t hb
    obtain ⟨j,hj⟩ := hb
    obtain ⟨s,x,hx,he⟩ := attain j
    obtain ⟨l,hl,hf⟩ := hj s
    have a := (hm l hl).1 x
    have b := hf x hx
    have hbt : base j ≤ t := by omega
    obtain ⟨i,hi⟩ := h j
    refine ⟨i,?_⟩
    intro m
    obtain ⟨l0,⟨n,hn⟩,h0⟩ := hi m
    obtain ⟨l1,h1,hb1⟩ := hj n
    refine ⟨l1,h1,?_⟩
    intro y hy
    have c := h0 y hy
    have e := compare j n t hbt l1 (hm l1 h1) hb1 y
    rw [hn] at c
    omega

theorem resource_dominance_step {D : Type}
    (r R inc cap : D → Int) (h H c : Int)
    (hr : ∀ i, r i ≤ R i) (hh : h ≤ H)
    (safe : ∀ i, R i + inc i ≤ cap i) :
    (∀ i, r i + inc i ≤ cap i) ∧
    (∀ i, r i + inc i ≤ R i + inc i) ∧ h+c ≤ H+c := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have a := hr i
    have b := safe i
    omega
  · intro i
    have a := hr i
    omega
  · omega

theorem rounded_step (h H c rounded delta : Int)
    (hl : h ≤ H) (hu : H ≤ h+delta)
    (lo : H+c ≤ rounded) (hi : rounded ≤ H+c+delta) :
    h+c ≤ rounded ∧ rounded ≤ h+c+2*delta := by omega

theorem mandatory_margin (base m outside p q hit : Int)
    (hp : hit ≤ p) (hq : hit ≤ q) :
    base - min m outside ≤
      base - hit - min (m-p) (outside-q) := by omega

inductive CostPath {X : Type} (edge : X → X → Int → Prop) :
    X → X → Int → Prop
  | nil (x : X) : CostPath edge x x 0
  | cons {x y z : X} {c s : Int}
      (e : edge x y c) (tail : CostPath edge y z s) :
      CostPath edge x z (c+s)

theorem reweight_path {X : Type} (edge : X → X → Int → Prop)
    (pot : X → Int) {x z : X} {c : Int}
    (p : CostPath edge x z c) :
    CostPath (fun a b w => ∃ k, edge a b k ∧ w = k+pot b-pot a)
      x z (c+pot z-pot x) := by
  induction p with
  | nil x =>
    have h : (0 : Int)+pot x-pot x = 0 := by omega
    rw [h]
    exact CostPath.nil x
  | @cons a b c w s he tail ih =>
    have e : (∃ k, edge a b k ∧
      w+pot b-pot a = k+pot b-pot a) := ⟨w,he,rfl⟩
    have v := CostPath.cons e ih
    have h : (w+s)+pot c-pot a =
      (w+pot b-pot a)+(s+pot c-pot b) := by omega
    rw [h]
    exact v

end BoundedTemporal

