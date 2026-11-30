import Std

namespace AdaptiveHistories

structure WorldMachine (X A O Y : Type) where
  obs : X → A → O
  output : X → A → Y
  next : X → A → X

def StepInvariant {X A O Y M : Type} (w : WorldMachine X A O Y)
    (cell : M → X → Prop) (ctrl : M → A → O → Y × M) : Prop :=
  ∀ m x a, cell m x →
    (ctrl m a (w.obs x a)).1 = w.output x a ∧
    cell (ctrl m a (w.obs x a)).2 (w.next x a)

def ClosedCover {X A O Y M : Type} (w : WorldMachine X A O Y)
    (cell : M → X → Prop) : Prop :=
  ∀ m a o, (∃ x, cell m x ∧ w.obs x a = o) →
    ∃ z : Y × M, ∀ x, cell m x → w.obs x a = o →
      z.1 = w.output x a ∧ cell z.2 (w.next x a)

theorem cover_controller_iff {X A O Y M : Type} [Inhabited Y] [Inhabited M]
    (w : WorldMachine X A O Y) (cell : M → X → Prop) :
    ClosedCover w cell ↔ ∃ ctrl, StepInvariant w cell ctrl := by
  constructor
  · intro h
    classical
    let ctrl : M → A → O → Y × M := fun m a o =>
      if hex : ∃ x, cell m x ∧ w.obs x a = o then
        Classical.choose (h m a o hex)
      else (default, default)
    refine ⟨ctrl, ?_⟩
    intro m x a hx
    have hex : ∃ z, cell m z ∧ w.obs z a = w.obs x a := ⟨x,hx,rfl⟩
    simp only [ctrl, dif_pos hex]
    exact Classical.choose_spec (h m a (w.obs x a) hex) x hx rfl
  · intro h
    rcases h with ⟨ctrl,hc⟩
    intro m a o _
    refine ⟨ctrl m a o, ?_⟩
    intro x hx ho
    simpa only [ho] using hc m x a hx

def worldTrace {X A O Y : Type} (w : WorldMachine X A O Y) :
    X → List A → List Y
  | _, [] => []
  | x, a :: as => w.output x a :: worldTrace w (w.next x a) as

def controllerTrace {X A O Y M : Type} (w : WorldMachine X A O Y)
    (ctrl : M → A → O → Y × M) : X → M → List A → List Y
  | _, _, [] => []
  | x, m, a :: as =>
      (ctrl m a (w.obs x a)).1 ::
        controllerTrace w ctrl (w.next x a) (ctrl m a (w.obs x a)).2 as

theorem trace_simulation {X A O Y M : Type}
    (w : WorldMachine X A O Y) (cell : M → X → Prop)
    (ctrl : M → A → O → Y × M) (h : StepInvariant w cell ctrl)
    (x : X) (m : M) (as : List A) (hx : cell m x) :
    controllerTrace w ctrl x m as = worldTrace w x as := by
  induction as generalizing x m with
  | nil => rfl
  | cons a rest ih =>
    have hh := h m x a hx
    simp only [controllerTrace, worldTrace]
    rw [hh.1, ih (w.next x a) (ctrl m a (w.obs x a)).2 hh.2]

inductive Reach {X A O Y M : Type} (w : WorldMachine X A O Y)
    (ctrl : M → A → O → Y × M) (initial : X → M) : X → M → Prop
  | start (x : X) : Reach w ctrl initial x (initial x)
  | advance {x : X} {m : M} (h : Reach w ctrl initial x m) (a : A) :
      Reach w ctrl initial (w.next x a) (ctrl m a (w.obs x a)).2

theorem reachable_cover {X A O Y M : Type} [Inhabited Y] [Inhabited M]
    (w : WorldMachine X A O Y) (ctrl : M → A → O → Y × M)
    (initial : X → M)
    (correct : ∀ x m a, Reach w ctrl initial x m →
      (ctrl m a (w.obs x a)).1 = w.output x a) :
    (∀ x, ∃ m, Reach w ctrl initial x m) ∧
      ClosedCover w (fun m x => Reach w ctrl initial x m) := by
  constructor
  · intro x
    exact ⟨initial x, Reach.start x⟩
  · apply (cover_controller_iff w (fun m x => Reach w ctrl initial x m)).mpr
    refine ⟨ctrl, ?_⟩
    intro m x a hx
    exact ⟨correct x m a hx, Reach.advance hx a⟩

theorem take_append_prefix {α : Type} (xs ys : List α) (k : Nat)
    (h : k ≤ xs.length) : (xs ++ ys).take k = xs.take k := by
  induction xs generalizing k with
  | nil =>
    have hk : k = 0 := by simpa using h
    subst k
    rfl
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk : k ≤ xs.length := by
        simp only [List.length_cons] at h
        omega
      change a :: (xs ++ ys).take k = a :: xs.take k
      rw [ih k hk]

theorem filter_length_partition {α : Type} (keep : α → Bool) (xs : List α) :
    (xs.filter keep).length + (xs.filter (fun x => ! keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : keep a <;> simp [List.filter, h] <;> omega

theorem filter_append_exact {α : Type} (keep : α → Bool) (xs ys : List α) :
    (xs ++ ys).filter keep = xs.filter keep ++ ys.filter keep := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : keep a <;> simp [List.filter, h, ih]

theorem reserve_exact {α : Type} (keep : α → Bool) (front tail : List α)
    (k budget : Nat) (size : k + budget ≤ front.length)
    (deleted : (front.filter (fun x => ! keep x)).length ≤ budget) :
    ((front ++ tail).filter keep).take k = (front.filter keep).take k := by
  have hc := filter_length_partition keep front
  rw [filter_append_exact]
  exact take_append_prefix _ _ _ (by omega)

theorem envelope_update {X : Type} (oldScore newScore : X → Int)
    (oldOmitted newOmitted : X → Prop) (bound newBound : Int)
    (hOld : ∀ x, oldOmitted x → oldScore x ≤ bound)
    (hBound : bound ≤ newBound)
    (update : ∀ x, newOmitted x →
      (oldOmitted x ∧ newScore x = oldScore x) ∨ newScore x ≤ newBound) :
    ∀ x, newOmitted x → newScore x ≤ newBound := by
  intro x hx
  rcases update x hx with ⟨ho,he⟩ | hn
  · rw [he]
    exact Int.le_trans (hOld x ho) hBound
  · exact hn

theorem selection_certificate {X : Type} (score : X → Int)
    (selected omitted : X → Prop) (kth upper : Int)
    (hs : ∀ x, selected x → kth ≤ score x)
    (ho : ∀ x, omitted x → score x ≤ upper)
    (gap : upper < kth) :
    ∀ x y, selected x → omitted y → score y < score x := by
  intro x y hx hy
  have a := hs x hx
  have b := ho y hy
  omega

def isum : List Int → Int
  | [] => 0
  | a :: xs => a + isum xs

theorem map_sum_nonnegative {X : Type} (d : X → Int) (xs : List X)
    (h : ∀ x, 0 ≤ d x) : 0 ≤ isum (xs.map d) := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [List.map_cons,isum]
    have hx := h x
    omega

theorem map_sum_nonpositive {X : Type} (d : X → Int) (xs : List X)
    (h : ∀ x, d x ≤ 0) : isum (xs.map d) ≤ 0 := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [List.map_cons,isum]
    have hx := h x
    omega

theorem swap_identifies {X : Type} (d : X → Int) (a : X) (rest : List X)
    (swap : ∀ x y, ∃ common : Int, common + d x = 0 ∧ common + d y = 0)
    (base : isum ((a :: rest).map d) = 0) : ∀ x, d x = 0 := by
  have he : ∀ x, d x = d a := by
    intro x
    rcases swap x a with ⟨c,hx,ha⟩
    omega
  have hz : d a + isum (rest.map d) = 0 := by simpa only [List.map_cons,isum] using base
  by_cases hp : 0 ≤ d a
  · have hn := map_sum_nonnegative d rest (fun x => by rw [he x]; exact hp)
    intro x
    rw [he x]
    omega
  · have hn := map_sum_nonpositive d rest (fun x => by rw [he x]; omega)
    intro x
    rw [he x]
    omega

theorem weighted_swap_identifies {X : Type} (w u v : X → Int)
    (a : X) (rest : List X) (weight : ∀ x, w x ≠ 0)
    (swap : ∀ x y, ∃ c : Int,
      c + w x * (u x - v x) = 0 ∧ c + w y * (u y - v y) = 0)
    (base : isum ((a :: rest).map (fun x => w x * (u x - v x))) = 0) :
    ∀ x, u x = v x := by
  have h := swap_identifies (fun x => w x * (u x - v x)) a rest swap base
  intro x
  have hm : w x * (u x - v x) = 0 := h x
  rcases Int.mul_eq_zero.mp hm with hw | hd
  · exact False.elim (weight x hw)
  · omega

end AdaptiveHistories

