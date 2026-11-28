import Mathlib

/-!
# One-round protocols for linear readers over a finite field: the exact frontier

A *producer* holds a state `c : ι → K` over a finite field `K` with `q` elements. A *consumer*
holds an input `x : X` and wants the reading `c ⬝ᵥ y x`, where `y : X → ι → K` says which
linear functional of the state each input reads (for a bilinear reader `cᵀMx`, `y x = M x`;
for a quadratic reader `wᵀGw` of a matrix state, `y w = w wᵀ`).

In a one-round protocol the consumer first sends `up x` from an alphabet `U` (`H` symbols), the
producer answers `down c (up x)` from an alphabet `Msg` (`B` symbols), and the consumer outputs
`dec x answer`. The maps `up`, `down`, `dec` are arbitrary, not necessarily linear.

* `fiber_bound`: for every uplink symbol `u`, the readings sent through `u` span a subspace of
  dimension `d_u` with `q ^ d_u ≤ B`. Nothing non-linear beats the linear dimension count.
* `count_bound`: hence `|range y \ {0}| ≤ H · (q ^ ⌊log_q B⌋ - 1)`. The early message (`H = 1`)
  and the late message (`B = q`) are the two extreme cases; the bound is necessary, not
  sufficient.
* `protocol_of_cover`: conversely, if every reading lies in the span of `d` vectors attached to
  its uplink symbol, a protocol with `B = q ^ d` exists. Together with `fiber_bound` this says the
  achievable pairs `(H, B)` are exactly the covers of the readings by `H` subspaces of dimension
  at most `log_q B`.
-/

noncomputable section

namespace OneRoundReaders

open Module Submodule

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {ι : Type*} [Fintype ι]

/-- A one-round protocol in which the consumer speaks first. -/
structure Protocol (K ι X U Msg : Type*) where
  /-- uplink: what the consumer sends about its input -/
  up : X → U
  /-- downlink: what the producer answers, from its state and the uplink symbol -/
  down : (ι → K) → U → Msg
  /-- decoder: what the consumer outputs -/
  dec : X → Msg → K

/-- The protocol computes the reading `c ↦ c ⬝ᵥ y x` exactly, for every state and input. -/
def Protocol.Computes {X U Msg : Type*} (P : Protocol K ι X U Msg) (y : X → ι → K) : Prop :=
  ∀ (c : ι → K) (x : X), P.dec x (P.down c (P.up x)) = c ⬝ᵥ y x

omit [DecidableEq K] in
/-- Readings against a linearly independent finite family are jointly surjective. -/
theorem dual_surjective {T : Set (ι → K)} [Fintype T]
    (hT : LinearIndependent K ((↑) : T → ι → K)) :
    Function.Surjective (fun c : ι → K => fun t : T => c ⬝ᵥ (t : ι → K)) := by
  let Y : Matrix T ι K := fun t => (t : ι → K)
  have hrank : Y.rank = Fintype.card T := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card hT
  have htop : LinearMap.range Y.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hrank
  intro w
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.mp htop w
  refine ⟨c, ?_⟩
  funext t
  have h := congrFun hc t
  rw [← h, Matrix.mulVecLin_apply]
  show c ⬝ᵥ (t : ι → K) = (t : ι → K) ⬝ᵥ c
  exact dotProduct_comm _ _

/-- **Fiber bound.** The readings sent through one uplink symbol span a subspace whose size
`q ^ d` is at most the downlink alphabet, for arbitrary (non-linear) encoders and decoders. -/
theorem fiber_bound {X U Msg : Type*} [Fintype Msg] (P : Protocol K ι X U Msg)
    (y : X → ι → K) (hP : P.Computes y) (u : U) :
    Fintype.card K ^ finrank K (span K (y '' (P.up ⁻¹' {u}))) ≤ Fintype.card Msg := by
  classical
  obtain ⟨T, hTS, hspan, hli⟩ := exists_linearIndependent K (y '' (P.up ⁻¹' {u}))
  have : Fintype T := Fintype.ofFinite T
  have hd : finrank K (span K (y '' (P.up ⁻¹' {u}))) = Fintype.card T := by
    rw [← hspan]
    have h := finrank_span_eq_card hli
    rwa [Subtype.range_coe] at h
  choose sec hsec using dual_surjective hli
  have hinj : Function.Injective (fun w : T → K => P.down (sec w) u) := by
    intro w w' hww
    rw [← hsec w, ← hsec w']
    funext t
    obtain ⟨x, hx, hxt⟩ := hTS t.2
    have hxu : P.up x = u := hx
    have h₁ := hP (sec w) x
    have h₂ := hP (sec w') x
    rw [hxu] at h₁ h₂
    have h := congrArg (P.dec x) hww
    simp only at h
    rw [h₁, h₂, hxt] at h
    exact h
  calc Fintype.card K ^ finrank K (span K (y '' (P.up ⁻¹' {u})))
      = Fintype.card (T → K) := by rw [hd, Fintype.card_fun]
    _ ≤ Fintype.card Msg := Fintype.card_le_of_injective _ hinj

/-- The subspace spanned by the readings of one uplink symbol has dimension at most
`⌊log_q B⌋`. -/
theorem fiber_dim_le {X U Msg : Type*} [Fintype Msg] (P : Protocol K ι X U Msg)
    (y : X → ι → K) (hP : P.Computes y) (u : U) :
    finrank K (span K (y '' (P.up ⁻¹' {u}))) ≤ Nat.log (Fintype.card K) (Fintype.card Msg) :=
  Nat.le_log_of_pow_le Fintype.one_lt_card (fiber_bound P y hP u)

open Classical in
/-- **Counting form.** `|range y \ {0}| ≤ H · (q ^ ⌊log_q B⌋ - 1)`. -/
theorem count_bound {X U Msg : Type*} [Fintype U] [Fintype Msg] (P : Protocol K ι X U Msg)
    (y : X → ι → K) (hP : P.Computes y) :
    (Finset.univ.filter (fun z : ι → K => z ≠ 0 ∧ ∃ x, y x = z)).card ≤
      Fintype.card U * (Fintype.card K ^ Nat.log (Fintype.card K) (Fintype.card Msg) - 1) := by
  classical
  set S : U → Submodule K (ι → K) := fun u => span K (y '' (P.up ⁻¹' {u})) with hS
  set N : U → Finset (ι → K) := fun u => Finset.univ.filter (fun z => z ∈ S u ∧ z ≠ 0) with hN
  have hsub : Finset.univ.filter (fun z : ι → K => z ≠ 0 ∧ ∃ x, y x = z) ⊆
      Finset.univ.biUnion N := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hz0, x, rfl⟩ := hz
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hN, Finset.mem_filter]
    exact ⟨P.up x, subset_span ⟨x, rfl, rfl⟩, hz0⟩
  have hN_card : ∀ u, (N u).card ≤
      Fintype.card K ^ Nat.log (Fintype.card K) (Fintype.card Msg) - 1 := by
    intro u
    have hall : (Finset.univ.filter (fun z : ι → K => z ∈ S u)).card =
        Fintype.card K ^ finrank K (S u) := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K) (V := S u)]
    have hsplit : Finset.univ.filter (fun z : ι → K => z ∈ S u) =
        insert 0 (N u) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hN]
      constructor
      · intro hz
        by_cases h0 : z = 0
        · exact Or.inl h0
        · exact Or.inr ⟨hz, h0⟩
      · rintro (rfl | ⟨hz, -⟩)
        · exact (S u).zero_mem
        · exact hz
    have h0 : (0 : ι → K) ∉ N u := by simp [hN]
    have hcard : (N u).card + 1 = Fintype.card K ^ finrank K (S u) := by
      rw [← hall, hsplit, Finset.card_insert_of_notMem h0]
    have hdim := fiber_dim_le P y hP u
    have hpow : Fintype.card K ^ finrank K (S u) ≤
        Fintype.card K ^ Nat.log (Fintype.card K) (Fintype.card Msg) :=
      Nat.pow_le_pow_right Fintype.card_pos hdim
    omega
  calc (Finset.univ.filter (fun z : ι → K => z ≠ 0 ∧ ∃ x, y x = z)).card
      ≤ (Finset.univ.biUnion N).card := Finset.card_le_card hsub
    _ ≤ ∑ u, (N u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : U, (Fintype.card K ^ Nat.log (Fintype.card K) (Fintype.card Msg) - 1) :=
        Finset.sum_le_sum fun u _ => hN_card u
    _ = Fintype.card U * (Fintype.card K ^ Nat.log (Fintype.card K) (Fintype.card Msg) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [Fintype K] [DecidableEq K] in
/-- **Sufficiency.** If every reading lies in the span of `d` vectors attached to its uplink
symbol, there is a protocol with downlink alphabet `Fin d → K` (`q ^ d` symbols): the producer
sends its readings against the `d` vectors and the consumer recombines them. -/
theorem protocol_of_cover {X U : Type*} (y : X → ι → K) (up : X → U) {d : ℕ}
    (g : U → Fin d → ι → K) (hcov : ∀ x, y x ∈ span K (Set.range (g (up x)))) :
    ∃ P : Protocol K ι X U (Fin d → K), P.up = up ∧ P.Computes y := by
  have hcoef : ∀ x, ∃ a : Fin d → K, ∑ i, a i • g (up x) i = y x := fun x =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (hcov x)
  choose a ha using hcoef
  refine ⟨⟨up, fun c u i => c ⬝ᵥ g u i, fun x m => ∑ i, a x i * m i⟩, rfl, ?_⟩
  intro c x
  simp only
  rw [← ha x, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- The two extremes. **Early** (`H = 1`): the downlink needs `q ^ dim span(range y)` symbols. -/
theorem early_bound {X Msg : Type*} [Fintype Msg] (P : Protocol K ι X Unit Msg)
    (y : X → ι → K) (hP : P.Computes y) :
    Fintype.card K ^ finrank K (span K (Set.range y)) ≤ Fintype.card Msg := by
  have h := fiber_bound P y hP ()
  have hset : y '' (P.up ⁻¹' {()}) = Set.range y := by
    ext z; simp
  rwa [hset] at h

omit [Fintype K] [DecidableEq K] in
/-- **Late** (`B = q`): one field element suffices once the uplink names a line through the
reading; here the uplink is the reading itself. -/
theorem late_protocol {X : Type*} (y : X → ι → K) :
    ∃ P : Protocol K ι X (ι → K) (Fin 1 → K), P.up = y ∧ P.Computes y :=
  protocol_of_cover y y (fun z _ => z) fun _ => subset_span ⟨0, rfl⟩

/-- **Non-vacuity and sharpness of the count.** Over `ZMod 2` with `ι = Fin 2` and the identity
reader, the early protocol attains `H · (B - 1) = 3 = |K² \ {0}|`. -/
theorem early_identity_two :
    ∃ P : Protocol (ZMod 2) (Fin 2) (Fin 2 → ZMod 2) Unit (Fin 2 → ZMod 2),
      P.Computes id ∧
      (Finset.univ.filter (fun z : Fin 2 → ZMod 2 => z ≠ 0 ∧ ∃ x, id x = z)).card = 3 := by
  refine ⟨⟨fun _ => (), fun c _ => c, fun x m => m ⬝ᵥ x⟩, fun _ _ => rfl, ?_⟩
  decide

/-! ## Quadratic readers of a matrix state

The producer stores a matrix `C : Fin k × Fin k → K` and the consumer with input `w` wants
`wᵀ C w = C ⬝ᵥ (w ⊗ w)`. An early message (no uplink) that serves every reader `w ∈ K^k`
needs at least `q ^ (k(k+1)/2)` symbols: the readings `w ⊗ w` contain `k(k+1)/2` linearly
independent vectors, the `0/1` matrices of the supports of the unordered pairs. Sending the
diagonal and the symmetrized off-diagonal sums attains this, so the bound is exact. -/

/-- The reading vector `w ⊗ w` of the quadratic reader `w`. -/
def quadReading {k : ℕ} (w : Fin k → K) : Fin k × Fin k → K := fun ij => w ij.1 * w ij.2

/-- The `0/1` matrix of the support of an unordered pair. -/
def pairMatrix {k : ℕ} (z : Sym2 (Fin k)) : Fin k × Fin k → K :=
  fun ij => if ij.1 ∈ z ∧ ij.2 ∈ z then 1 else 0

omit [Fintype K] [DecidableEq K] in
theorem pairMatrix_mem_range {k : ℕ} (z : Sym2 (Fin k)) :
    pairMatrix (K := K) z ∈ Set.range (quadReading (K := K) (k := k)) := by
  classical
  refine ⟨fun a => if a ∈ z then 1 else 0, ?_⟩
  funext ij
  simp only [quadReading, pairMatrix]
  by_cases h₁ : ij.1 ∈ z <;> by_cases h₂ : ij.2 ∈ z <;> simp [h₁, h₂]

omit [Fintype K] [DecidableEq K] in
theorem pairMatrix_linearIndependent {k : ℕ} :
    LinearIndependent K (pairMatrix (K := K) (k := k)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hoff : ∀ a b : Fin k, a ≠ b → g s(a, b) = 0 := by
    intro a b hab
    have h := congrFun hg (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairMatrix, Pi.zero_apply] at h
    rw [Finset.sum_eq_single s(a, b)] at h
    · simpa [Sym2.mem_mk_left, Sym2.mem_mk_right] using h
    · intro z _ hz
      have hn : ¬ (a ∈ z ∧ b ∈ z) := fun h' => hz ((Sym2.mem_and_mem_iff hab).mp h')
      simp [hn]
    · simp
  intro z
  induction z using Sym2.ind with
  | h a b =>
    by_cases hab : a = b
    · subst hab
      have h := congrFun hg (a, a)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairMatrix, Pi.zero_apply,
        and_self] at h
      rw [Finset.sum_eq_single s(a, a)] at h
      · simpa using h
      · intro z _ hz
        by_cases ha : a ∈ z
        · obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp ha
          have hc : a ≠ c := fun h' => hz (by rw [h'])
          simp [hoff a c hc]
        · simp [ha]
      · simp
    · exact hoff a b hab

/-- **Certifying every quadratic reader early.** A protocol without uplink that gives every
reader `w ∈ K^k` the exact value `wᵀ C w` of an arbitrary matrix state needs at least
`q ^ (k(k+1)/2)` downlink symbols. -/
theorem quadratic_early_bound {k : ℕ} {Msg : Type*} [Fintype Msg]
    (P : Protocol K (Fin k × Fin k) (Fin k → K) Unit Msg)
    (hP : P.Computes (quadReading (K := K))) :
    Fintype.card K ^ Nat.choose (k + 1) 2 ≤ Fintype.card Msg := by
  have h := early_bound P _ hP
  have hle : Nat.choose (k + 1) 2 ≤
      finrank K (span K (Set.range (quadReading (K := K) (k := k)))) := by
    have h₁ := finrank_span_eq_card (pairMatrix_linearIndependent (K := K) (k := k))
    rw [Sym2.card, Fintype.card_fin] at h₁
    rw [← h₁]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨z, rfl⟩
    exact pairMatrix_mem_range z
  calc Fintype.card K ^ Nat.choose (k + 1) 2
      ≤ Fintype.card K ^ finrank K (span K (Set.range (quadReading (K := K) (k := k)))) :=
        Nat.pow_le_pow_right Fintype.card_pos hle
    _ ≤ Fintype.card Msg := h

end OneRoundReaders

end
