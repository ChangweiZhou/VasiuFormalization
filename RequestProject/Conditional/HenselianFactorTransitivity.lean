import Mathlib
import RequestProject.Conditional.HenselianFactorSelection

/-!
# Transitivity of completed local factors from invariant idempotents (long-run §9)

The factor-index action is proved transitive directly from the fixed-ring
identity.  This deliberately avoids comparing factor indices with prime
orbits or decomposition groups.
-/

namespace VasiuICM.Conditional

open scoped BigOperators

variable {R C Q : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing C] [Algebra R C] [Group Q] [Fintype Q]
  {P : HenselianFiniteAlgebraDecomposition R C}

/-- Coordinate formula for an automorphism after choosing the inverse image
of a factor index.
-/
lemma factorProjection_map_eq
    (F : HenselianFactorFunctoriality P) (σ : C ≃ₐ[R] C) (l : P.Index) (x : C) :
    letI := P.factor_commRing l; letI := P.factor_algebra l
    letI := P.factor_commRing (F.factorPermutation σ l)
    letI := P.factor_algebra (F.factorPermutation σ l)
    P.factorProjection (F.factorPermutation σ l) (σ x) =
      F.factorEquiv σ l (P.factorProjection l x) := by
  convert congr_arg ( fun f => f x ) ( F.factorEquiv_comp_projection σ l ) using 1 <;> rfl

/-- Functoriality sends each primitive factor idempotent to the idempotent of
the permuted factor. -/
lemma map_factorIdempotent
    (F : HenselianFactorFunctoriality P) (σ : C ≃ₐ[R] C) (j : P.Index) :
    σ (P.factorIdempotent j) = P.factorIdempotent (F.factorPermutation σ j) :=
  F.map_factorIdempotent σ j

/-- The sum of primitive idempotents over a finite set is idempotent.
-/
lemma sum_factorIdempotent_isIdempotent (O : Finset P.Index) :
    IsIdempotentElem (∑ j ∈ O, P.factorIdempotent j) := by
  induction' O using Finset.induction with j O hj ih;
  all_goals try exact?
  · simp +decide [IsIdempotentElem]
  · simp_all +decide [ IsIdempotentElem, add_mul, mul_add, Finset.sum_add_distrib ];
    have h_ortho : ∀ k ∈ O, P.factorIdempotent j * P.factorIdempotent k = 0 ∧ P.factorIdempotent k * P.factorIdempotent j = 0 := by
      exact fun k hk => ⟨ P.factorIdempotent_orthogonal ( by aesop ), P.factorIdempotent_orthogonal ( by aesop ) ⟩;
    simp_all +decide [ mul_comm, Finset.mul_sum _ _ _, Finset.sum_mul ];
    exact P.factorIdempotent_isIdempotent j

/-- A sum of factor idempotents is nonzero when its indexing set is nonempty.
-/
lemma sum_factorIdempotent_ne_zero {O : Finset P.Index} {j : P.Index} (hj : j ∈ O) :
    ∑ k ∈ O, P.factorIdempotent k ≠ 0 := by
  intro h;
  apply_fun (P.factorProjection j) at h;
  simp_all +decide [ HenselianFiniteAlgebraDecomposition.factorProjection, HenselianFiniteAlgebraDecomposition.factorIdempotent ];
  rw [ eq_comm ] at h;
  cases P;
  simp_all +decide [ IsLocalRing ]

/-- A sum over a proper set of factor indices is not one.
-/
lemma sum_factorIdempotent_ne_one {O : Finset P.Index} {j : P.Index} (hj : j ∉ O) :
    ∑ k ∈ O, P.factorIdempotent k ≠ 1 := by
  contrapose! hj with h;
  contrapose! h;
  intro H;
  apply_fun P.factorProjection j at H ; simp_all +decide [ HenselianFiniteAlgebraDecomposition.factorProjection ];
  simp_all +decide [ HenselianFiniteAlgebraDecomposition.factorIdempotent ];
  cases P ; aesop

/-- The idempotent obtained by summing over the orbit of one factor is
fixed by the whole acting group.
-/
lemma orbitFactorIdempotent_fixed
    (F : HenselianFactorFunctoriality P) (ρ : Q →* (C ≃ₐ[R] C)) (i : P.Index) (g : Q) :
    letI := P.indexFintype
    letI := P.indexDecEq
    let O := Finset.univ.image (fun q : Q => F.factorPermutation (ρ q) i)
    ρ g (∑ k ∈ O, P.factorIdempotent k) = ∑ k ∈ O, P.factorIdempotent k := by
  simp +decide [map_sum]
  refine' Finset.sum_bij (fun k hk => (F.factorPermutation (ρ g)) k) _ _ _ _ <;> simp +decide
  · intro a; use g * a; simp +decide;
  · exact fun a => ⟨ g⁻¹ * a, by simp +decide [ map_mul ] ⟩;
  · exact fun a => map_factorIdempotent F (ρ g) ((F.factorPermutation (ρ a)) i)

omit [HenselianLocalRing R] [Fintype Q] in
/-- Any invariant idempotent is trivial when the fixed ring is the local
base and the base acts faithfully. -/
lemma invariant_idempotent_eq_zero_or_one
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (hfaithful : FaithfulSMul R C) {e : C} (he : IsIdempotentElem e)
    (hfix : ∀ g : Q, ρ g e = e) : e = 0 ∨ e = 1 := by
  -- By hypothesis, $e$ is in the fixed ring, so there exists $r \in R$ such that $e = \text{algebraMap } R C r$.
  obtain ⟨r, hr⟩ : ∃ r : R, e = algebraMap R C r := by
    have := hInv;
    exact this.isInvariant e hfix |> fun ⟨ r, hr ⟩ => ⟨ r, hr.symm ⟩;
  simp_all +decide [ IsIdempotentElem ];
  have := IsLocalRing.isIdempotentElem_eq_zero_or_one ( show IsIdempotentElem r from by simpa [ ← map_mul, ← map_add ] using! congr_arg ( fun x => x = ( algebraMap R C ) r ) he ) ; aesop;

/-- **Long-run §9: factor transitivity from invariant idempotents.**
If `C^Q = R`, the algebra map `R → C` is injective, and automorphisms act
functorially on the local factors, then the induced action on factor indices is
pretransitive.  A proper orbit would define a nontrivial invariant idempotent;
it would come from an idempotent of the local base, hence be zero or one,
contradicting its factor projections.
-/
theorem factorIndexAction_isPretransitive
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (hfaithful : FaithfulSMul R C) :
    letI : MulAction Q P.Index := F.factorIndexAction ρ
    MulAction.IsPretransitive Q P.Index := by
  haveI := P.indexFintype; haveI := P.indexDecEq;
  by_contra h_not_transitive;
  obtain ⟨i, j, hij⟩ : ∃ i j : P.Index, ¬∃ q : Q, F.factorPermutation (ρ q) i = j := by
    simp_all +decide [ MulAction.isPretransitive_iff ];
    convert h_not_transitive using 1 <;> rfl;
  -- Let $e = \sum_{k \in O} P.factorIdempotent k$ where $O$ is the orbit of $i$ under the action of $Q$.
  set O := Finset.univ.image (fun q : Q => F.factorPermutation (ρ q) i)
  set e := ∑ k ∈ O, P.factorIdempotent k;
  -- By `orbitFactorIdempotent_fixed`, `e` is an invariant idempotent.
  have he_inv : ∀ g : Q, ρ g e = e := by
    convert orbitFactorIdempotent_fixed F ρ i using 1;
    convert Iff.rfl
  have he_idempotent : IsIdempotentElem e := by
    exact sum_factorIdempotent_isIdempotent O
  -- By `invariant_idempotent_eq_zero_or_one`, `e` must be `0` or `1`.
  have he_zero_or_one : e = 0 ∨ e = 1 := by
    apply invariant_idempotent_eq_zero_or_one ρ hInv hfaithful he_idempotent he_inv;
  cases' he_zero_or_one with he_zero he_one;
  · exact absurd he_zero ( sum_factorIdempotent_ne_zero ( Finset.mem_image_of_mem _ ( Finset.mem_univ 1 ) ) );
  · exact sum_factorIdempotent_ne_one ( show j ∉ O from fun hj => hij <| by aesop ) he_one

/-
**Completed-local faithfulness repair: every factor is faithful under a
pretransitive structural action.**  This proof uses only faithfulness of the
whole finite algebra and transitivity on its product factors; it does not use
an algebra-valued point or any map to the valuation ring.
-/
theorem factor_faithful_of_pretransitive
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (htrans :
      letI : MulAction Q P.Index := F.factorIndexAction ρ
      MulAction.IsPretransitive Q P.Index)
    (hfaithful : FaithfulSMul R C)
    (j : P.Index) :
    letI := P.factor_commRing j
    letI := P.factor_algebra j
    FaithfulSMul R (P.Factor j) := by
  cases' hfaithful with hfaithful hfaithful;
  contrapose! hfaithful;
  obtain ⟨r, s, hrs⟩ : ∃ r s : R, r ≠ s ∧ (P.factorProjection j (algebraMap R C r)) = (P.factorProjection j (algebraMap R C s)) := by
    rw [ faithfulSMul_iff_algebraMap_injective ] at hfaithful;
    simp_all +decide [ Function.Injective ];
    tauto;
  -- By pretransitivity, for any $k \in P.Index$, there exists $q \in Q$ such that $q \cdot j = k$.
  have h_pretrans : ∀ k : P.Index, ∃ q : Q, F.factorPermutation (ρ q) j = k := by
    exact fun k => by obtain ⟨ q, hq ⟩ := htrans.exists_smul_eq j k; exact ⟨ q, hq ⟩ ;
  -- For any $k \in P.Index$, we have $P.factorProjection k (algebraMap R C r) = P.factorProjection k (algebraMap R C s)$.
  have h_eq : ∀ k : P.Index, P.factorProjection k (algebraMap R C r) = P.factorProjection k (algebraMap R C s) := by
    intro k
    obtain ⟨q, hq⟩ := h_pretrans k
    have h_eq : P.factorProjection (F.factorPermutation (ρ q) j) (ρ q (algebraMap R C r)) = P.factorProjection (F.factorPermutation (ρ q) j) (ρ q (algebraMap R C s)) := by
      rw [ factorProjection_map_eq, factorProjection_map_eq ] ; aesop;
    simp_all +decide [ HenselianFactorFunctoriality.factorEquiv_comp_projection ];
    rw [ ← hq, h_eq ];
  -- Since $P.factorProjection k (algebraMap R C r) = P.factorProjection k (algebraMap R C s)$ for all $k$, we have $algebraMap R C r = algebraMap R C s$.
  have h_eq_algMap : algebraMap R C r = algebraMap R C s := by
    convert P.decomposition.injective _;
    ext k; exact h_eq k;
  exact ⟨ r, s, fun a => by simp +decide [ Algebra.smul_def, h_eq_algMap ], hrs.1 ⟩

/-- **Long-run §10: order-two factor-count dichotomy.**  A nonempty finite
set on which a two-element group acts transitively has one or two elements.
This is derived from the actual factor-index action, not included in the
factor-functoriality package. -/
theorem factorIndex_card_eq_one_or_two
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hcard : Fintype.card Q = 2)
    (htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ;
      MulAction.IsPretransitive Q P.Index)
    [Nonempty P.Index] :
    letI := P.indexFintype
    Fintype.card P.Index = 1 ∨ Fintype.card P.Index = 2 := by
  letI := P.indexFintype
  letI : MulAction Q P.Index := F.factorIndexAction ρ
  letI : MulAction.IsPretransitive Q P.Index := htrans
  let i : P.Index := Classical.choice inferInstance
  have hsurj : Function.Surjective (fun q : Q => q • i) := fun j =>
    MulAction.exists_smul_eq Q i j
  have hle : Fintype.card P.Index ≤ 2 := by
    rw [← hcard]
    exact Fintype.card_le_of_surjective _ hsurj
  have hpos : 0 < Fintype.card P.Index := Fintype.card_pos_iff.mpr inferInstance
  omega

/-- **Long-run §§10–12: exact factor/stabilizer dichotomy.**  For the transitive
factor-index action induced by the order-two adjacent quotient, the number of
henselian local factors times the order of the stabilizer of any selected factor
is exactly two.  Consequently, the two-factor branch has trivial stabilizer and
the one-factor branch has full stabilizer.  This is the orbit–stabilizer bridge
between the completed factor decomposition and the split/full alternatives in
the source. -/
theorem factorIndex_card_mul_stabilizer_card
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hcard : Fintype.card Q = 2)
    (htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ;
      MulAction.IsPretransitive Q P.Index)
    (i : P.Index) :
    letI := P.indexFintype
    letI : MulAction Q P.Index := F.factorIndexAction ρ
    letI : Fintype (MulAction.stabilizer Q i) := Fintype.ofFinite _
    Fintype.card P.Index * Fintype.card (MulAction.stabilizer Q i) = 2 := by
  letI := P.indexFintype
  letI : MulAction Q P.Index := F.factorIndexAction ρ
  letI : MulAction.IsPretransitive Q P.Index := htrans
  letI : Fintype (MulAction.stabilizer Q i) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbit Q i) := Fintype.ofFinite _
  rw [← hcard]
  simpa [MulAction.orbit_eq_univ] using!
    (MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q i)

/-- **Long-run §§10–12, split branch.**  If the transitive order-two action has
two local factors, the stabilizer of each factor has order one. -/
theorem factorStabilizer_card_eq_one_of_index_card_eq_two
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hcard : Fintype.card Q = 2)
    (htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ;
      MulAction.IsPretransitive Q P.Index)
    (i : P.Index) (hIndex : letI := P.indexFintype; Fintype.card P.Index = 2) :
    letI : MulAction Q P.Index := F.factorIndexAction ρ
    letI : Fintype (MulAction.stabilizer Q i) := Fintype.ofFinite _
    Fintype.card (MulAction.stabilizer Q i) = 1 := by
  have h := factorIndex_card_mul_stabilizer_card F ρ hcard htrans i
  simp_all +decide

/-- **Long-run §§10–12, full branch.**  If the transitive order-two action has
one local factor, its stabilizer is the whole order-two group at the level of
cardinality. -/
theorem factorStabilizer_card_eq_two_of_index_card_eq_one
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hcard : Fintype.card Q = 2)
    (htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ;
      MulAction.IsPretransitive Q P.Index)
    (i : P.Index) (hIndex : letI := P.indexFintype; Fintype.card P.Index = 1) :
    letI : MulAction Q P.Index := F.factorIndexAction ρ
    letI : Fintype (MulAction.stabilizer Q i) := Fintype.ofFinite _
    Fintype.card (MulAction.stabilizer Q i) = 2 := by
  have h := factorIndex_card_mul_stabilizer_card F ρ hcard htrans i
  simp_all +decide

/-- **Long-run §§10–12, split branch in subgroup form.**  In the two-factor
branch, the stabilizer of a selected henselian factor is the trivial subgroup.
This is the precise group-theoretic form of the split alternative in the source. -/
theorem factorStabilizer_eq_bot_of_index_card_eq_two
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hcard : Fintype.card Q = 2)
    (htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ;
      MulAction.IsPretransitive Q P.Index)
    (i : P.Index) (hIndex : letI := P.indexFintype; Fintype.card P.Index = 2) :
    letI : MulAction Q P.Index := F.factorIndexAction ρ
    MulAction.stabilizer Q i = ⊥ := by
  refine Subgroup.card_eq_one.mp ?_
  convert factorStabilizer_card_eq_one_of_index_card_eq_two F ρ hcard htrans i hIndex using 1
  convert Nat.card_eq_fintype_card

omit [Fintype Q] in
/-- **Long-run §§10–12, full branch in subgroup form.**  In the one-factor
branch, every element of the adjacent order-two quotient stabilizes the selected
henselian factor, so its stabilizer is the whole group. -/
theorem factorStabilizer_eq_top_of_index_card_eq_one
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (i : P.Index) (hIndex : letI := P.indexFintype; Fintype.card P.Index = 1) :
    letI : MulAction Q P.Index := F.factorIndexAction ρ
    MulAction.stabilizer Q i = ⊤ := by
  ext g
  simp +decide [Fintype.card_eq_one_iff] at hIndex
  simp +decide [hIndex.choose_spec i, MulAction.mem_stabilizer_iff]
  exact hIndex.choose_spec _

end VasiuICM.Conditional