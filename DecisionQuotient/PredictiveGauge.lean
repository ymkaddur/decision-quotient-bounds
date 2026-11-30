import Std

namespace PredictiveGauge

theorem normalization_iff {I : Type} (a b : I → Int) (anchor : I) :
    (∀ i, a i - a anchor = b i - b anchor) ↔
      ∃ k : Int, ∀ i, a i = b i + k := by
  constructor
  · intro h
    refine ⟨a anchor - b anchor, ?_⟩
    intro i
    have e := h i
    omega
  · intro h
    obtain ⟨k,hk⟩ := h
    intro i
    have hi := hk i
    have ha := hk anchor
    omega

def Sharp {X : Type} (live : X → Prop) (cost : X → Int) (m : Int) : Prop :=
  (∀ x, live x → cost x ≤ m) ∧ ∃ x, live x ∧ cost x = m

theorem common_group_exact {X Y : Type}
    (live : X → Prop) (edge : X → Y → Prop)
    (past : X → Int) (cost : X → Y → Int) (h m : Int)
    (hp : Sharp live past h)
    (hm : ∀ x, live x → Sharp (edge x) (cost x) m) :
    Sharp (fun z : X × Y => live z.1 ∧ edge z.1 z.2)
      (fun z => past z.1 + cost z.1 z.2) (h+m) := by
  constructor
  · intro z hz
    have a := hp.1 z.1 hz.1
    have b := (hm z.1 hz.1).1 z.2 hz.2
    change past z.1 + cost z.1 z.2 ≤ h+m
    omega
  · obtain ⟨x,hx,hv⟩ := hp.2
    obtain ⟨y,hy,hw⟩ := (hm x hx).2
    refine ⟨(x,y),⟨hx,hy⟩,?_⟩
    change past x + cost x y = h+m
    omega

theorem group_upper_error {X Y : Type}
    (live : X → Prop) (edge : X → Y → Prop)
    (past : X → Int) (cost : X → Y → Int) (h top eps actual : Int)
    (hp : Sharp live past h)
    (upper : ∀ x, live x → ∀ y, edge x y → cost x y ≤ top)
    (near : ∀ x, live x → ∃ y, edge x y ∧ top-eps ≤ cost x y)
    (actualMax : Sharp (fun z : X × Y => live z.1 ∧ edge z.1 z.2)
      (fun z => past z.1 + cost z.1 z.2) actual) :
    h+top-eps ≤ actual ∧ actual ≤ h+top := by
  constructor
  · obtain ⟨x,hx,hv⟩ := hp.2
    obtain ⟨y,hy,hw⟩ := near x hx
    have a := actualMax.1 (x,y) ⟨hx,hy⟩
    change past x + cost x y ≤ actual at a
    omega
  · obtain ⟨z,hz,hv⟩ := actualMax.2
    have a := hp.1 z.1 hz.1
    have b := upper z.1 hz.1 z.2 hz.2
    change past z.1 + cost z.1 z.2 = actual at hv
    omega

theorem legal_support_iff {X B : Type} (q : X → B)
    (live legal : X → Prop) (allowed : B → Prop)
    (exactGuard : ∀ x, legal x ↔ allowed (q x)) :
    (∀ x, live x → legal x) ↔
      ∀ b, (∃ x, live x ∧ q x = b) → allowed b := by
  constructor
  · intro h b hb
    obtain ⟨x,hx,he⟩ := hb
    rw [← he]
    exact (exactGuard x).mp (h x hx)
  · intro h x hx
    exact (exactGuard x).mpr (h (q x) ⟨x,hx,rfl⟩)

theorem certified_policy_loss {P : Type} (value approx : P → Int)
    (optimal chosen : P) (eps : Int)
    (opt : ∀ p, value optimal ≤ value p)
    (apxopt : ∀ p, approx chosen ≤ approx p)
    (bound : ∀ p, value p ≤ approx p ∧ approx p ≤ value p+eps) :
    value optimal ≤ value chosen ∧ value chosen ≤ value optimal+eps := by
  have a := opt chosen
  have b := apxopt optimal
  have c := (bound chosen).1
  have d := (bound optimal).2
  omega

def total : List Int → Int
  | [] => 0
  | a :: xs => a + total xs

theorem shift_total (xs : List Int) (a : Int) :
    total (xs.map (fun v => v+a)) =
      total xs + total (xs.map (fun _ => a)) := by
  induction xs with
  | nil => simp [total]
  | cons x rest ih =>
    simp only [List.map_cons,total,ih]
    omega

inductive UpperCoupled : List Int → List Int → List Int → Prop
  | nil : UpperCoupled [] [] []
  | cons {x y e : Int} {xs ys es : List Int} :
      x ≤ y → y ≤ x+e → UpperCoupled xs ys es →
        UpperCoupled (x::xs) (y::ys) (e::es)

theorem coupled_sum {xs ys es : List Int} (h : UpperCoupled xs ys es) :
    total xs ≤ total ys ∧ total ys ≤ total xs+total es := by
  induction h with
  | nil => simp [total]
  | @cons x y e xs ys es hlo hhi tail ih =>
    simp only [total]
    have a := ih.1
    have b := ih.2
    omega

theorem writer_product_injective {I J X U M W E T : Type}
    (x : I → J → X) (u : I → J → U)
    (enc : X → M) (current : X → W)
    (receipt : X → U → E) (target : X → U → T)
    (hcur : ∀ a b, enc a = enc b → current a = current b)
    (hpost : ∀ a b v w, enc a = enc b →
      receipt a v = receipt b w → target a v = target b w)
    (currentSep : ∀ i k j l, current (x i j) = current (x k l) → i = k)
    (receiptSame : ∀ i j l, receipt (x i j) (u i j) = receipt (x i l) (u i l))
    (targetSep : ∀ i j l, target (x i j) (u i j) = target (x i l) (u i l) → j = l) :
    Function.Injective (fun p : I × J => enc (x p.1 p.2)) := by
  intro p q eq
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  change enc (x i j) = enc (x k l) at eq
  have hi := currentSep i k j l (hcur _ _ eq)
  subst k
  have hj := targetSep i j l (hpost _ _ _ _ eq (receiptSame i j l))
  subst l
  rfl

theorem writer_collision_impossible {X U P M E T : Type}
    (producer : X → P) (enc : P → M) (receipt : X → U → E)
    (target : X → U → T) (x y : X) (v w : U)
    (hp : producer x = producer y)
    (he : receipt x v = receipt y w)
    (ht : target x v ≠ target y w) :
    ¬ (∃ decode : M → E → T, ∀ a b,
      decode (enc (producer a)) (receipt a b) = target a b) := by
  intro h
  obtain ⟨decode,hd⟩ := h
  have a := hd x v
  have b := hd y w
  rw [hp,he] at a
  exact ht (a.symm.trans b)

end PredictiveGauge

