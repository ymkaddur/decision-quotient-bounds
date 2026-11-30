import Std

namespace ConditionalInformation

def Compatible {X F P O : Type}
    (read : P → Prop) (good : X → F → P → Prop)
    (obs : X → P → O) (x : X) (f : F) (z : P → O) : Prop :=
  ∀ p, read p → good x f p → obs x p = z p

theorem common_transcript_iff {X F P O : Type} [Inhabited O]
    (read : P → Prop) (good : X → F → P → Prop)
    (obs : X → P → O) (C : X → Prop) (f : X → F) :
    (∃ z, ∀ x, C x → Compatible read good obs x (f x) z) ↔
    (∀ p x y, read p → C x → C y →
      good x (f x) p → good y (f y) p → obs x p = obs y p) := by
  constructor
  · intro h p x y hp hx hy gx gy
    obtain ⟨z,hz⟩ := h
    exact (hz x hx p hp gx).trans (hz y hy p hp gy).symm
  · intro h
    classical
    let z : P → O := fun p =>
      if e : ∃ x, C x ∧ good x (f x) p then
        obs (Classical.choose e) p else default
    refine ⟨z,?_⟩
    intro x hx p hp gx
    have e : ∃ y, C y ∧ good y (f y) p := ⟨x,hx,gx⟩
    have hy := Classical.choose_spec e
    simp only [z,dif_pos e]
    exact h p x (Classical.choose e) hp hx hy.1 gx hy.2

theorem common_success_iff {X O A : Type}
    (obs : X → O) (success : X → A → Prop) :
    (∃ dec : O → A, ∀ x, success x (dec (obs x))) ↔
    ∀ z, ∃ a, ∀ x, obs x = z → success x a := by
  constructor
  · intro h z
    obtain ⟨dec,hd⟩ := h
    refine ⟨dec z,?_⟩
    intro x hx
    simpa only [hx] using hd x
  · intro h
    classical
    refine ⟨fun z => Classical.choose (h z),?_⟩
    intro x
    exact Classical.choose_spec (h (obs x)) x rfl

theorem robust_plan_iff {X F P O A : Type} [Inhabited F] [Inhabited O]
    (read : P → Prop) (good : X → F → P → Prop)
    (obs : X → P → O) (legal : X → F → Prop)
    (success : X → A → Prop) :
    (∀ z : P → O, ∃ a, ∀ x f, legal x f →
      Compatible read good obs x f z → success x a) ↔
    (∀ (C : X → Prop) (f : X → F),
      (∀ a, ∃ x, C x ∧ ¬ success x a) →
      (∀ x, C x → legal x (f x)) →
      ∃ p x y, read p ∧ C x ∧ C y ∧
        good x (f x) p ∧ good y (f y) p ∧ obs x p ≠ obs y p) := by
  classical
  constructor
  · intro h C f bad lf
    by_cases sep : ∃ p x y, read p ∧ C x ∧ C y ∧
        good x (f x) p ∧ good y (f y) p ∧ obs x p ≠ obs y p
    · exact sep
    · have eq : ∀ p x y, read p → C x → C y →
          good x (f x) p → good y (f y) p → obs x p = obs y p := by
        intro p x y hp hx hy gx gy
        by_cases he : obs x p = obs y p
        · exact he
        · exact False.elim (sep ⟨p,x,y,hp,hx,hy,gx,gy,he⟩)
      obtain ⟨z,hz⟩ := (common_transcript_iff read good obs C f).mpr eq
      obtain ⟨a,ha⟩ := h z
      obtain ⟨x,hx,hn⟩ := bad a
      exact False.elim (hn (ha x (f x) (lf x hx) (hz x hx)))
  · intro h z
    by_cases he : ∃ a, ∀ x f, legal x f →
        Compatible read good obs x f z → success x a
    · exact he
    · let C : X → Prop := fun x => ∃ f, legal x f ∧ Compatible read good obs x f z
      have bad : ∀ a, ∃ x, C x ∧ ¬ success x a := by
        intro a
        by_cases hb : ∃ x, C x ∧ ¬ success x a
        · exact hb
        · apply False.elim
          apply he
          refine ⟨a,?_⟩
          intro x f lf hf
          by_cases hs : success x a
          · exact hs
          · exact False.elim (hb ⟨x,⟨f,lf,hf⟩,hs⟩)
      let f : X → F := fun x =>
        if hx : C x then Classical.choose hx else default
      have both : ∀ x, C x →
          legal x (f x) ∧ Compatible read good obs x (f x) z := by
        intro x hx
        simp only [f,dif_pos hx]
        exact Classical.choose_spec hx
      obtain ⟨p,x,y,hp,hx,hy,gx,gy,hn⟩ :=
        h C f bad (fun x hx => (both x hx).1)
      exact False.elim (hn (((both x hx).2 p hp gx).trans
        ((both y hy).2 p hp gy).symm))

def Included {D : Type} (a b : D → Prop) : Prop :=
  ∀ d, a d → b d

def Hits {D : Type} (F S : D → Prop) : Prop :=
  ∃ d, F d ∧ S d

def Up {D : Type} (A : (D → Prop) → Prop) (F : D → Prop) : Prop :=
  ∃ G, A G ∧ Included G F

def Update {D : Type} (A : (D → Prop) → Prop)
    (S G : D → Prop) : Prop :=
  (A G ∧ Hits G S) ∨
    ∃ B d, A B ∧ S d ∧ G = (fun x => B x ∨ x = d)

theorem antichain_step {D : Type} (A : (D → Prop) → Prop)
    (S F : D → Prop) :
    Up (Update A S) F ↔ Up A F ∧ Hits F S := by
  constructor
  · intro h
    obtain ⟨G,hG,hsub⟩ := h
    rcases hG with h0 | h1
    · obtain ⟨d,hd,hs⟩ := h0.2
      exact ⟨⟨G,h0.1,hsub⟩,⟨d,hsub d hd,hs⟩⟩
    · obtain ⟨B,d,hB,hs,eq⟩ := h1
      subst G
      exact ⟨⟨B,hB,fun x hx => hsub x (Or.inl hx)⟩,
        ⟨d,hsub d (Or.inr rfl),hs⟩⟩
  · intro h
    obtain ⟨B,hB,hsub⟩ := h.1
    obtain ⟨d,hd,hs⟩ := h.2
    refine ⟨fun x => B x ∨ x = d, Or.inr ⟨B,d,hB,hs,rfl⟩,?_⟩
    intro x hx
    rcases hx with hb | he
    · exact hsub x hb
    · simpa only [he] using hd

def linSum {A : Type} (v : A → Int) : List (Int × A) → Int
  | [] => 0
  | t :: ts => t.1 * v t.2 + linSum v ts

theorem nonzero_combination {A : Type} (v : A → Int)
    (ts : List (Int × A)) (h : linSum v ts ≠ 0) :
    ∃ t ∈ ts, v t.2 ≠ 0 := by
  induction ts with
  | nil => exact False.elim (h rfl)
  | cons t rest ih =>
    by_cases ht : v t.2 = 0
    · have hr : linSum v rest ≠ 0 := by
        intro hz
        apply h
        simp [linSum,ht,hz]
      obtain ⟨u,hu,hn⟩ := ih hr
      exact ⟨u,by simp [hu],hn⟩
    · exact ⟨t,by simp,ht⟩

theorem cost_ordered_menu {A G : Type} (hit : G → A → Int)
    (price : A → Int) (keep : A → Prop)
    (repr : ∀ a, ∃ d : Int, ∃ ts : List (Int × A), d ≠ 0 ∧
      (∀ t ∈ ts, keep t.2 ∧ price t.2 ≤ price a) ∧
      ∀ g, d * hit g a = linSum (hit g) ts)
    (boolean : ∀ g a, hit g a = 0 ∨ hit g a = 1) :
    ∀ g a, hit g a = 1 →
      ∃ b, keep b ∧ price b ≤ price a ∧ hit g b = 1 := by
  intro g a ha
  obtain ⟨d,ts,hd,hk,hr⟩ := repr a
  have hn : linSum (hit g) ts ≠ 0 := by
    intro hz
    have e := hr g
    simp [ha,hz] at e
    exact hd e
  obtain ⟨t,ht,htn⟩ := nonzero_combination (hit g) ts hn
  have h1 := hk t ht
  rcases boolean g t.2 with hz | ho
  · exact False.elim (htn hz)
  · exact ⟨t.2,h1.1,h1.2,ho⟩

theorem detector_break_even (n g c e r : Int) :
    n*c + g*e + (n-g)*r < n*r ↔ n*c < g*(r-e) := by
  simp only [Int.sub_mul, Int.mul_sub]
  omega

theorem bounded_policy_regret {A : Type} (actual estimate : A → Int)
    (best chosen : A) (eps : Int)
    (opt : ∀ a, actual best ≤ actual a)
    (select : ∀ a, estimate chosen ≤ estimate a)
    (err : ∀ a, actual a-eps ≤ estimate a ∧ estimate a ≤ actual a+eps) :
    actual best ≤ actual chosen ∧ actual chosen ≤ actual best+2*eps := by
  have h := opt chosen
  have h0 := select best
  have h1 := (err chosen).1
  have h2 := (err best).2
  omega

end ConditionalInformation

