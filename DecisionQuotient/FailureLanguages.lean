import Std

namespace FailureLanguages

def Bad {X Z A : Type} (live : X → Prop)
    (compatible : X → Z → Prop) (fail : X → A → Prop)
    (a : A) (z : Z) : Prop :=
  ∃ x, live x ∧ compatible x z ∧ fail x a

theorem safe_iff_disjoint {X Z A : Type} (live : X → Prop)
    (compatible : X → Z → Prop) (fail : X → A → Prop)
    (part : Z → Prop) (a : A) :
    (∀ x z, live x → compatible x z → part z → ¬ fail x a) ↔
      ∀ z, part z → ¬ Bad live compatible fail a z := by
  constructor
  · intro h z hz hb
    obtain ⟨x,hx,hc,hf⟩ := hb
    exact h x z hx hc hz hf
  · intro h x z hx hc hz hf
    exact h z hz ⟨x,hx,hc,hf⟩

theorem restrict_language {X Z A : Type} (live : X → Prop)
    (compatible : X → Z → Prop) (fail : X → A → Prop)
    (part : Z → Prop) (a : A) (z : Z) :
    Bad live (fun x z => compatible x z ∧ part z) fail a z ↔
      Bad live compatible fail a z ∧ part z := by
  constructor
  · intro h
    obtain ⟨x,hx,⟨hc,hp⟩,hf⟩ := h
    exact ⟨⟨x,hx,hc,hf⟩,hp⟩
  · intro h
    obtain ⟨⟨x,hx,hc,hf⟩,hp⟩ := h
    exact ⟨x,hx,⟨hc,hp⟩,hf⟩

theorem language_equiv_safe {Z : Type} (bad other part : Z → Prop)
    (eq : ∀ z, bad z ↔ other z) :
    (∀ z, part z → ¬ bad z) ↔
      ∀ z, part z → ¬ other z := by
  constructor
  · intro h z hz ho
    exact h z hz ((eq z).mpr ho)
  · intro h z hz hb
    exact h z hz ((eq z).mp hb)

def foldJoin {B : Type} (join : B → B → B) (x : B) : List B → B
  | [] => x
  | y :: ys => foldJoin join (join x y) ys

theorem remap_fold {B C : Type} (join : B → B → B)
    (join' : C → C → C) (f : B → C)
    (h : ∀ x y, f (join x y) = join' (f x) (f y))
    (x : B) (xs : List B) :
    f (foldJoin join x xs) = foldJoin join' (f x) (xs.map f) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [foldJoin,List.map_cons]
    rw [ih, h]

theorem remap_fold_iff {B C : Type} (join : B → B → B)
    (join' : C → C → C) (f : B → C) :
    (∀ x xs, f (foldJoin join x xs) = foldJoin join' (f x) (xs.map f)) ↔
      ∀ x y, f (join x y) = join' (f x) (f y) := by
  constructor
  · intro h x y
    exact h x [y]
  · intro h x xs
    exact remap_fold join join' f h x xs

theorem maximal_cover_test {B : Type} (le : B → B → Prop)
    (all kept test : B → Prop)
    (subset : ∀ x, kept x → all x)
    (cover : ∀ x, all x → ∃ y, kept y ∧ le x y)
    (mono : ∀ x y, le x y → test x → test y) :
    (∃ x, all x ∧ test x) ↔ ∃ x, kept x ∧ test x := by
  constructor
  · intro h
    obtain ⟨x,hx,ht⟩ := h
    obtain ⟨y,hy,hl⟩ := cover x hx
    exact ⟨y,hy,mono x y hl ht⟩
  · intro h
    obtain ⟨x,hx,ht⟩ := h
    exact ⟨x,subset x hx,ht⟩

theorem universal_tests_separate {B : Type} (S T : B → Prop)
    (h : ∀ test : B → Prop, (∃ x, S x ∧ test x) ↔
      (∃ x, T x ∧ test x)) : ∀ x, S x ↔ T x := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := (h (fun y => y = x)).mp ⟨x,hx,rfl⟩
    simpa only [he] using hy
  · intro hx
    obtain ⟨y,hy,he⟩ := (h (fun y => y = x)).mpr ⟨x,hx,rfl⟩
    simpa only [he] using hy

theorem transport_relation_iff {X B O : Type}
    (q : X → B) (live : X → Prop)
    (step : X → O → X → Prop) (abstract : B → O → B → Prop)
    (uniform : ∀ x o b, abstract (q x) o b ↔
      ∃ y, step x o y ∧ q y = b)
    (o : O) (b : B) :
    (∃ y, (∃ x, live x ∧ step x o y) ∧ q y = b) ↔
      ∃ a, (∃ x, live x ∧ q x = a) ∧ abstract a o b := by
  constructor
  · intro h
    obtain ⟨y,⟨x,hx,hs⟩,he⟩ := h
    exact ⟨q x,⟨x,hx,rfl⟩,(uniform x o b).mpr ⟨y,hs,he⟩⟩
  · intro h
    obtain ⟨a,⟨x,hx,he⟩,ha⟩ := h
    rw [← he] at ha
    obtain ⟨y,hs,hb⟩ := (uniform x o b).mp ha
    exact ⟨y,⟨x,hx,hs⟩,hb⟩

end FailureLanguages

