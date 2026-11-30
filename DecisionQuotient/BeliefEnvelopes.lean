import Std

namespace BeliefEnvelopes

def Sharp {X D : Type} (score : D → X → Int) (S : X → Prop)
    (d : D) (h : Int) : Prop :=
  (∀ x, S x → score d x ≤ h) ∧ ∃ x, S x ∧ score d x = h

theorem sharp_unique {X D : Type} (score : D → X → Int)
    (S : X → Prop) (d : D) (a b : Int)
    (ha : Sharp score S d a) (hb : Sharp score S d b) : a = b := by
  obtain ⟨x, hx, ex⟩ := ha.2
  obtain ⟨y, hy, ey⟩ := hb.2
  have h1 := hb.1 x hx
  have h2 := ha.1 y hy
  omega

theorem sharp_cap {X D : Type} (score : D → X → Int)
    (S : X → Prop) (d : D) (h cap : Int)
    (hs : Sharp score S d h) :
    (∀ x, S x → score d x ≤ cap) ↔ h ≤ cap := by
  constructor
  · intro hc
    obtain ⟨x,hx,he⟩ := hs.2
    have hh := hc x hx
    omega
  · intro hc x hx
    exact Int.le_trans (hs.1 x hx) hc

theorem pullback_support {X Y D E : Type} (s : D → X → Int)
    (t : E → Y → Int) (S : X → Prop) (F : X → Y)
    (pull : E → D) (shift : E → Int) (u : E) (h : Int)
    (law : ∀ x, t u (F x) = s (pull u) x + shift u)
    (hs : Sharp s S (pull u) h) :
    Sharp t (fun y => ∃ x, S x ∧ F x = y) u (h + shift u) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,he⟩ := hy
    rw [← he, law]
    have hh := hs.1 x hx
    omega
  · obtain ⟨x,hx,he⟩ := hs.2
    exact ⟨F x, ⟨x,hx,rfl⟩, by rw [law,he]⟩

theorem union_support {X D : Type} (s : D → X → Int)
    (S T : X → Prop) (d : D) (a b : Int)
    (ha : Sharp s S d a) (hb : Sharp s T d b) :
    Sharp s (fun x => S x ∨ T x) d (max a b) := by
  by_cases hab : a ≤ b
  · have hm : max a b = b := by omega
    rw [hm]
    constructor
    · intro x hx
      rcases hx with hx | hx
      · exact Int.le_trans (ha.1 x hx) hab
      · exact hb.1 x hx
    · obtain ⟨x,hx,he⟩ := hb.2
      exact ⟨x,Or.inr hx,he⟩
  · have hba : b ≤ a := by omega
    have hm : max a b = a := by omega
    rw [hm]
    constructor
    · intro x hx
      rcases hx with hx | hx
      · exact ha.1 x hx
      · exact Int.le_trans (hb.1 x hx) hba
    · obtain ⟨x,hx,he⟩ := ha.2
      exact ⟨x,Or.inl hx,he⟩

theorem directional_approx {X D : Type} (s : D → X → Int)
    (S T : X → Prop) (d : D) (a b eps : Int)
    (_ha : Sharp s S d a) (hb : Sharp s T d b)
    (_h : a ≤ b) (he : b ≤ a + eps) (cap : Int)
    (slack : a + eps ≤ cap) : ∀ x, T x → s d x ≤ cap := by
  intro x hx
  have hh := hb.1 x hx
  omega

theorem blind_overwrite_iff {X I M : Type}
    (enc : X → M) (total : X → Int) (part : I → X → Int) :
    (∀ x y, enc x = enc y → total x = total y) ∧
    (∀ i x y, enc x = enc y →
      total x - part i x = total y - part i y) ↔
    (∀ x y, enc x = enc y → total x = total y) ∧
    (∀ i x y, enc x = enc y → part i x = part i y) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i x y he
    have a := h.1 x y he
    have b := h.2 i x y he
    omega
  · intro h
    refine ⟨h.1, ?_⟩
    intro i x y he
    rw [h.1 x y he, h.2 i x y he]

theorem overwrite_injective {X I M : Type}
    (enc : X → M) (total : X → Int) (part : I → X → Int)
    (distinguish : ∀ x y, (∀ i, part i x = part i y) → x = y)
    (hbase : ∀ x y, enc x = enc y → total x = total y)
    (hpost : ∀ i x y, enc x = enc y →
      total x - part i x = total y - part i y) :
    Function.Injective enc := by
  have h := (blind_overwrite_iff enc total part).mp ⟨hbase,hpost⟩
  intro x y he
  exact distinguish x y (fun i => h.2 i x y he)

theorem bounded_sum (n cap s : Nat) (h : s ≤ n * cap) :
    ∃ xs : List Nat, xs.length = n ∧
      (∀ x ∈ xs, x ≤ cap) ∧ xs.sum = s := by
  induction n generalizing s with
  | zero =>
    have hs : s = 0 := by simpa using h
    subst s
    exact ⟨[], by simp⟩
  | succ n ih =>
    have h' : s ≤ n * cap + cap := by
      simpa only [Nat.succ_mul] using h
    by_cases hs : s ≤ cap
    · obtain ⟨xs,hl,hb,hz⟩ := ih 0 (Nat.zero_le _)
      refine ⟨s :: xs, by simp [hl], ?_, by simp [hz]⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · simpa only [he] using hs
      · exact hb x he
    · have ht : s - cap ≤ n * cap := by omega
      obtain ⟨xs,hl,hb,hz⟩ := ih (s-cap) ht
      refine ⟨cap :: xs, by simp [hl], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with he | he
        · simp [he]
        · exact hb x he
      · simp only [List.sum_cons,hz]
        omega

theorem sum_le_cap (xs : List Nat) (cap : Nat)
    (h : ∀ x ∈ xs, x ≤ cap) :
    xs.sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, x ≤ cap := by
      intro x hx
      exact h x (by simp [hx])
    have hh := ih ht
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem anchor_feasible_iff (n k cap S t : Nat) :
    (∃ un ch : List Nat, un.length = n ∧ ch.length = k ∧
      (∀ x ∈ un, x ≤ cap) ∧ (∀ x ∈ ch, x ≤ cap) ∧
      un.sum = t ∧ un.sum + ch.sum = S) ↔
    t ≤ n * cap ∧ t ≤ S ∧ S - t ≤ k * cap := by
  constructor
  · intro h
    obtain ⟨un,ch,hu,hc,hbu,hbc,ht,hs⟩ := h
    have a := sum_le_cap un cap hbu
    have b := sum_le_cap ch cap hbc
    rw [hu,ht] at a
    rw [hc] at b
    omega
  · intro h
    obtain ⟨un,hu,hbu,ht⟩ := bounded_sum n cap t h.1
    obtain ⟨ch,hc,hbc,hs⟩ := bounded_sum k cap (S-t) h.2.2
    refine ⟨un,ch,hu,hc,hbu,hbc,ht,?_⟩
    omega

theorem anchor_update_bounds (oldTotal oldTouched untouched newSum
    n k lo hi : Int)
    (split : oldTotal = oldTouched + untouched)
    (htl : k*lo ≤ oldTouched) (hth : oldTouched ≤ k*hi)
    (hul : n*lo ≤ untouched) (huh : untouched ≤ n*hi) :
    max (n*lo) (oldTotal-k*hi) + newSum ≤ untouched+newSum ∧
    untouched+newSum ≤ min (n*hi) (oldTotal-k*lo) + newSum := by
  have a : oldTotal-k*hi ≤ untouched := by omega
  have b : untouched ≤ oldTotal-k*lo := by omega
  constructor
  · have h : max (n*lo) (oldTotal-k*hi) ≤ untouched := by omega
    omega
  · have h : untouched ≤ min (n*hi) (oldTotal-k*lo) := by omega
    omega

end BeliefEnvelopes

