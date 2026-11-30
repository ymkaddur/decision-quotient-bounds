import Std

namespace ResourceCovers

structure Machine (X E R O Y : Type) where
  obs : X → E → R → O
  output : X → E → Y
  next : X → E → R → X
  legal : X → E → R → Prop

def Initializable {X P M : Type} (p : X → P) (cell : M → X → Prop) : Prop :=
  ∀ y, (∃ x, p x = y) → ∃ m, ∀ x, p x = y → cell m x

theorem initial_fibers_iff {X P M : Type} [Inhabited M]
    (p : X → P) (cell : M → X → Prop) :
    Initializable p cell ↔ ∃ init : P → M, ∀ x, cell (init (p x)) x := by
  constructor
  · intro h
    classical
    let init : P → M := fun y =>
      if hy : ∃ x, p x = y then Classical.choose (h y hy) else default
    refine ⟨init, ?_⟩
    intro x
    have hy : ∃ z, p z = p x := ⟨x, rfl⟩
    simp only [init, dif_pos hy]
    exact Classical.choose_spec (h (p x) hy) x rfl
  · intro h
    rcases h with ⟨init, hi⟩
    intro y _
    refine ⟨init y, ?_⟩
    intro x hx
    simpa only [hx] using hi x

def ClosedControlled {X E R O Y M : Type}
    (w : Machine X E R O Y) (cell : M → X → Prop) : Prop :=
  ∀ m e, ∃ r : R, (∀ x, cell m x → w.legal x e r) ∧
    ∀ o, (∃ x, cell m x ∧ w.obs x e r = o) →
      ∃ z : Y × M, ∀ x, cell m x → w.obs x e r = o →
        z.1 = w.output x e ∧ cell z.2 (w.next x e r)

def Invariant {X E R O Y M : Type}
    (w : Machine X E R O Y) (cell : M → X → Prop)
    (pick : M → E → R) (step : M → E → O → Y × M) : Prop :=
  ∀ m x e, cell m x →
    w.legal x e (pick m e) ∧
    (step m e (w.obs x e (pick m e))).1 = w.output x e ∧
    cell (step m e (w.obs x e (pick m e))).2 (w.next x e (pick m e))

theorem controlled_cover_iff {X E R O Y M : Type} [Inhabited Y] [Inhabited M]
    (w : Machine X E R O Y) (cell : M → X → Prop) :
    ClosedControlled w cell ↔
      ∃ pick : M → E → R, ∃ step : M → E → O → Y × M,
        Invariant w cell pick step := by
  constructor
  · intro h
    classical
    let pick : M → E → R := fun m e => Classical.choose (h m e)
    have hc : ∀ m e, (∀ x, cell m x → w.legal x e (pick m e)) ∧
        ∀ o, (∃ x, cell m x ∧ w.obs x e (pick m e) = o) →
          ∃ z : Y × M, ∀ x, cell m x → w.obs x e (pick m e) = o →
            z.1 = w.output x e ∧ cell z.2 (w.next x e (pick m e)) := by
      intro m e
      exact Classical.choose_spec (h m e)
    let step : M → E → O → Y × M := fun m e o =>
      if hex : ∃ x, cell m x ∧ w.obs x e (pick m e) = o then
        Classical.choose ((hc m e).2 o hex)
      else (default, default)
    refine ⟨pick, step, ?_⟩
    intro m x e hx
    refine ⟨(hc m e).1 x hx, ?_⟩
    have hex : ∃ z, cell m z ∧ w.obs z e (pick m e) = w.obs x e (pick m e) :=
      ⟨x, hx, rfl⟩
    simp only [step, dif_pos hex]
    exact Classical.choose_spec ((hc m e).2 _ hex) x hx rfl
  · intro h
    rcases h with ⟨pick, step, hi⟩
    intro m e
    refine ⟨pick m e, ?_, ?_⟩
    · intro x hx
      exact (hi m x e hx).1
    · intro o _
      refine ⟨step m e o, ?_⟩
      intro x hx ho
      simpa only [ho] using (hi m x e hx).2

def TraceGood {X E R O Y M : Type}
    (w : Machine X E R O Y) (cell : M → X → Prop)
    (pick : M → E → R) (step : M → E → O → Y × M) :
    X → M → List E → Prop
  | x, m, [] => cell m x
  | x, m, e :: es =>
    w.legal x e (pick m e) ∧
    (step m e (w.obs x e (pick m e))).1 = w.output x e ∧
    TraceGood w cell pick step (w.next x e (pick m e))
      (step m e (w.obs x e (pick m e))).2 es

theorem arbitrary_trace {X E R O Y M : Type}
    (w : Machine X E R O Y) (cell : M → X → Prop)
    (pick : M → E → R) (step : M → E → O → Y × M)
    (h : Invariant w cell pick step) (x : X) (m : M)
    (es : List E) (hx : cell m x) :
    TraceGood w cell pick step x m es := by
  induction es generalizing x m with
  | nil => exact hx
  | cons e rest ih =>
    have hh := h m x e hx
    exact ⟨hh.1, hh.2.1, ih _ _ hh.2.2⟩

inductive Reach {X E R O Y M P : Type}
    (w : Machine X E R O Y) (p : X → P) (init : P → M)
    (pick : M → E → R) (step : M → E → O → Y × M) : X → M → Prop
  | start (x : X) : Reach w p init pick step x (init (p x))
  | advance {x : X} {m : M} (h : Reach w p init pick step x m) (e : E) :
      Reach w p init pick step (w.next x e (pick m e))
        (step m e (w.obs x e (pick m e))).2

theorem reachable_controlled_cover {X E R O Y M P : Type}
    [Inhabited Y] [Inhabited M]
    (w : Machine X E R O Y) (p : X → P) (init : P → M)
    (pick : M → E → R) (step : M → E → O → Y × M)
    (correct : ∀ x m e, Reach w p init pick step x m →
      w.legal x e (pick m e) ∧
      (step m e (w.obs x e (pick m e))).1 = w.output x e) :
    Initializable p (fun m x => Reach w p init pick step x m) ∧
      ClosedControlled w (fun m x => Reach w p init pick step x m) := by
  constructor
  · apply (initial_fibers_iff p (fun m x => Reach w p init pick step x m)).mpr
    exact ⟨init, fun x => Reach.start x⟩
  · apply (controlled_cover_iff w (fun m x => Reach w p init pick step x m)).mpr
    refine ⟨pick, step, ?_⟩
    intro m x e hx
    have hh := correct x m e hx
    exact ⟨hh.1, hh.2, Reach.advance hx e⟩

def isum : List Int → Int
  | [] => 0
  | c :: cs => c + isum cs

def allowance (rho : Int) : List Int → Int
  | [] => 0
  | _ :: cs => rho + allowance rho cs

inductive CostPath {X : Type} (edge : X → X → Int → Prop) :
    X → X → List Int → Prop
  | nil (x : X) : CostPath edge x x []
  | cons {x y z : X} {c : Int} {cs : List Int}
      (h : edge x y c) (tail : CostPath edge y z cs) :
      CostPath edge x z (c :: cs)

theorem path_potential {X : Type} (edge : X → X → Int → Prop)
    (v : X → Int) (rho : Int)
    (h : ∀ x y c, edge x y c → c + v y ≤ rho + v x)
    {x y : X} {cs : List Int} (path : CostPath edge x y cs) :
    isum cs + v y ≤ allowance rho cs + v x := by
  induction path with
  | nil x => simp [isum, allowance]
  | @cons x y z c cs he tail ih =>
    have hh := h x y c he
    simp only [isum, allowance]
    omega

theorem uniform_cost_bound {X : Type} (edge : X → X → Int → Prop)
    (v : X → Int) (rho B : Int)
    (h : ∀ x y c, edge x y c → c + v y ≤ rho + v x)
    {x y : X} {cs : List Int} (path : CostPath edge x y cs)
    (hx : v x ≤ B) (hy : 0 ≤ v y) :
    isum cs ≤ allowance rho cs + B := by
  have hh := path_potential edge v rho h path
  omega

theorem sum_interval {X : Type} (f lo hi : X → Int) (xs : List X)
    (h : ∀ x ∈ xs, lo x ≤ f x ∧ f x ≤ hi x) :
    isum (xs.map lo) ≤ isum (xs.map f) ∧
      isum (xs.map f) ≤ isum (xs.map hi) := by
  induction xs with
  | nil => simp [isum]
  | cons x rest ih =>
    have hx := h x (by simp)
    have hr : ∀ z ∈ rest, lo z ≤ f z ∧ f z ≤ hi z := by
      intro z hz
      exact h z (by simp [hz])
    have hh := ih hr
    simp only [List.map_cons, isum]
    constructor <;> omega

theorem replace_endpoint (total rest old new : Int) (h : total = rest + old) :
    total - old + new = rest + new := by omega

theorem interval_decision (lo hi value threshold : Int)
    (hl : lo ≤ value) (hh : value ≤ hi) :
    (threshold ≤ lo → threshold ≤ value) ∧
      (hi < threshold → value < threshold) := by
  constructor <;> omega

end ResourceCovers

