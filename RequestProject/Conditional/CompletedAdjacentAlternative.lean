import Mathlib
import RequestProject.Conditional.CompletedFactorDichotomy
import RequestProject.Verified.QuadraticFromOrderTwo
import RequestProject.Verified.StageFractionField

/-!
# The selected completed adjacent-factor alternative

This file continues the completed local argument of `GST_src/ST.tex`, as reconstructed
in the streamlined source, while retaining the section on the completed tensor algebra.
No map out of a fraction-field normalization is used.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

variable {R C V Q : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing C] [Algebra R C] [CommRing V] [Algebra R V] [IsLocalRing V]
  [Group Q] [Fintype Q]
  {P : HenselianFiniteAlgebraDecomposition R C}

/-
**Algebra-valued factor selection (completed adjacent stage, §7).**
A map of `R`-algebras from the finite henselian algebra to a local `R`-algebra
factors through one and only one local factor, and the factor map is itself an
`R`-algebra map.  This is the algebra-map strengthening of the factor-selection
statement used for the completed point in the source.
-/
theorem existsUnique_algFactor_of_map_to_local (sec : C →ₐ[R] V) :
    ∃! j : P.Index,
      ∃ g : (letI := P.factor_commRing j; letI := P.factor_algebra j;
          P.Factor j →ₐ[R] V),
        letI := P.factor_commRing j; letI := P.factor_algebra j
        sec = g.comp (P.factorProjection j) := by
  -- Mathlib Dec 2026: algebra maps carry a scalar field too, so the factor map is built
  -- explicitly from the ring map and its compatibility with `R`.
  obtain ⟨j, ⟨g, hg⟩, huniq⟩ := P.existsUnique_factor_of_map_to_local sec.toRingHom
  letI := P.factor_commRing j
  letI := P.factor_algebra j
  have hcomm : ∀ r : R, g (algebraMap R (P.Factor j) r) = algebraMap R V r := by
    intro r
    have h1 := congrArg (fun f : C →+* V => f (algebraMap R C r)) hg
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes] at h1
    exact h1.symm
  refine ⟨j, ⟨{ g with commutes' := hcomm }, ?_⟩, ?_⟩
  · ext x
    exact congrArg (fun f : C →+* V => f x) hg
  · rintro y ⟨g', hg'⟩
    letI := P.factor_commRing y
    letI := P.factor_algebra y
    exact huniq y ⟨g'.toRingHom, by
      ext x
      exact congrArg (fun f : C →ₐ[R] V => f x) hg'⟩

/-- **Selected completed factor index (§7).**  This is the unique local factor
through which the actual completed section factors. -/
noncomputable def selectedFactorIndex (sec : C →ₐ[R] V) : P.Index :=
  (existsUnique_algFactor_of_map_to_local (P := P) sec).choose

/-- **Selected completed factor (§7).** -/
abbrev SelectedCompletedFactor (sec : C →ₐ[R] V) : Type _ :=
  P.Factor (selectedFactorIndex (P := P) sec)

/-- **The actual section on the selected completed factor (§7).**  It is obtained
by factoring the tensor-level section, never by extending a fraction-field map. -/
noncomputable def selectedCompletedFactorSection (sec : C →ₐ[R] V) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    SelectedCompletedFactor (P := P) sec →ₐ[R] V :=
  (existsUnique_algFactor_of_map_to_local (P := P) sec).choose_spec.1.choose

/-
The selected section recomposes to the original completed section.
-/
theorem selectedCompletedFactorSection_comp (sec : C →ₐ[R] V) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    sec = (selectedCompletedFactorSection (P := P) sec).comp
      (P.factorProjection (selectedFactorIndex (P := P) sec)) := by
  -- Mathlib v4.31: `grind` no longer closes this; it is the defining property of the choice.
  exact (existsUnique_algFactor_of_map_to_local (P := P) sec).choose_spec.1.choose_spec

/-- **Selected-factor faithfulness (§8).**  The actual selected section makes the
factor structural map faithful whenever the base map to the local target is
faithful. -/
theorem selectedFactor_faithful (sec : C →ₐ[R] V) [FaithfulSMul R V] :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    FaithfulSMul R (SelectedCompletedFactor (P := P) sec) := by
  letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
  letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
  rw [faithfulSMul_iff_algebraMap_injective]
  intro x y hxy
  apply (faithfulSMul_iff_algebraMap_injective R V).mp inferInstance
  simpa using! congrArg (selectedCompletedFactorSection (P := P) sec) hxy

/-
**One-factor product equivalence (§10).**  If the henselian decomposition
has one factor, its selected factor projection is an `R`-algebra equivalence.
This is derived from the product decomposition rather than assumed.
-/
noncomputable def oneFactorEquiv (sec : C →ₐ[R] V)
    (hIndex : letI := P.indexFintype; Fintype.card P.Index = 1) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    C ≃ₐ[R] SelectedCompletedFactor (P := P) sec := by
  letI := P.indexFintype
  letI := P.indexDecEq
  let i := selectedFactorIndex (P := P) sec
  letI := P.factor_commRing i
  letI := P.factor_algebra i
  apply AlgEquiv.ofBijective (P.factorProjection i)
  -- Mathlib Dec 2026: proved directly; with one index, evaluation at it is bijective.
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hIndex
  have hU : ∀ j, j = i := fun j => (hx j).trans (hx i).symm
  letI := fun i => P.factor_commRing i
  letI := fun i => P.factor_algebra i
  have hev : Function.Bijective (fun z : (j : P.Index) → P.Factor j => z i) := by
    constructor
    · intro z w hzw
      funext j
      obtain rfl := hU j
      exact hzw
    · intro b
      refine ⟨fun j => (hU j) ▸ b, ?_⟩
      rfl
  exact hev.comp P.decomposition.bijective

/-- **Transported one-factor action (§10).**  The actual quotient action on the
completed algebra is conjugated across the derived one-factor equivalence. -/
noncomputable def selectedOneFactorAction (sec : C →ₐ[R] V)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hIndex : letI := P.indexFintype; Fintype.card P.Index = 1) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    Q →* (SelectedCompletedFactor (P := P) sec ≃ₐ[R]
      SelectedCompletedFactor (P := P) sec) := by
  letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
  letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
  let E := oneFactorEquiv (P := P) sec hIndex
  exact
    { toFun := fun q => E.symm.trans ((ρ q).trans E)
      map_one' := by ext x; simp [E]
      map_mul' := by intro q₁ q₂; ext x; simp [E] }

/-
**One-factor invariant identity (§10).**  The fixed-ring identity transports
from the completed algebra to its unique selected local factor.
-/
theorem selectedOneFactor_isInvariant (sec : C →ₐ[R] V)
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (hIndex : letI := P.indexFintype; Fintype.card P.Index = 1) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    letI : MulSemiringAction Q (SelectedCompletedFactor (P := P) sec) :=
      MulSemiringAction.compHom _ (selectedOneFactorAction (P := P) sec ρ hIndex)
    Algebra.IsInvariant R (SelectedCompletedFactor (P := P) sec) Q := by
  convert Algebra.IsInvariant.mk ?_ using 1;
  intro b hb; have := hInv; exact (by
  convert this.isInvariant ( ( oneFactorEquiv ( P := P ) sec hIndex ).symm b ) _;
  · constructor <;> intro h <;> simp_all +decide [ Algebra.smul_def ];
  · -- Lean 4.31: the action on the factor unfolds to this conjugate directly.
    intro g
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    apply (oneFactorEquiv (P := P) sec hIndex).injective
    rw [AlgEquiv.apply_symm_apply]
    exact hb g);

/-- A two-element finite type consists of any chosen pair of distinct elements. -/
lemma eq_or_eq_of_card_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (hcard : Fintype.card ι = 2) (k : ι) :
    k = i ∨ k = j := by
  by_contra h
  push_neg at h
  have : 2 < Fintype.card ι := Finset.two_lt_card.mpr
    ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, k, Finset.mem_univ _, hij, h.1.symm, h.2.symm⟩
  omega

/-
**Actual two-factor product equivalence (§9).**  In the two-factor branch,
the completed algebra is the product of the section-selected factor with itself;
the second coordinate is transported along the factor equivalence induced by a
chosen nonidentity quotient element.
-/
noncomputable def completedAlgebra_equiv_selectedFactor_prod
    (F : HenselianFactorFunctoriality P) (sec : C →ₐ[R] V)
    (ρ : Q →* (C ≃ₐ[R] C)) (q : Q) (hq : q ≠ 1)
    (hcard : Fintype.card Q = 2)
    (htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ;
      MulAction.IsPretransitive Q P.Index)
    (hIndex : letI := P.indexFintype; Fintype.card P.Index = 2) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    C ≃ₐ[R] SelectedCompletedFactor (P := P) sec ×
      SelectedCompletedFactor (P := P) sec := by
  letI := P.indexFintype
  letI := P.indexDecEq
  letI := fun k => P.factor_commRing k
  letI := fun k => P.factor_algebra k
  letI : MulAction Q P.Index := F.factorIndexAction ρ
  let i := selectedFactorIndex (P := P) sec
  let j := F.factorPermutation (ρ q) i
  letI := P.factor_commRing i
  letI := P.factor_algebra i
  letI := P.factor_commRing j
  letI := P.factor_algebra j
  have hij : i ≠ j := by
    intro heq
    have hs := factorStabilizer_eq_bot_of_index_card_eq_two F ρ hcard htrans i hIndex
    have hmem : q ∈ MulAction.stabilizer Q i := by
      rw [MulAction.mem_stabilizer_iff]
      exact heq.symm
    rw [hs] at hmem
    exact hq (by simpa using! hmem)
  let pairHom : C →ₐ[R] P.Factor i × P.Factor i :=
    (P.factorProjection i).prod
      ((F.factorEquiv (ρ q) i).symm.toAlgHom.comp (P.factorProjection j))
  apply AlgEquiv.ofBijective pairHom
  constructor
  · intro x y hxy
    apply P.decomposition.injective
    funext k
    rcases eq_or_eq_of_card_two hij hIndex k with rfl | rfl
    · exact congrArg Prod.fst hxy
    · apply (F.factorEquiv (ρ q) i).symm.injective
      exact congrArg Prod.snd hxy
  · rintro ⟨a, b⟩
    let f : ∀ k, P.Factor k := fun k =>
      if hk : k = i then hk ▸ a else
        have hkj : k = j := (eq_or_eq_of_card_two hij hIndex k).resolve_left hk
        hkj ▸ (F.factorEquiv (ρ q) i b)
    refine ⟨P.decomposition.symm f, ?_⟩
    apply Prod.ext
    · change (P.decomposition (P.decomposition.symm f)) i = a
      rw [P.decomposition.apply_symm_apply]
      simp [f]
    · change (F.factorEquiv (ρ q) i).symm
          ((P.decomposition (P.decomposition.symm f)) j) = b
      rw [P.decomposition.apply_symm_apply]
      have hfj : f j = F.factorEquiv (ρ q) i b := by
        simp only [f]
        rw [dif_neg (Ne.symm hij)]
      rw [hfj]
      simp

/-
**Derived swap formula (§9).**  Under the actual two-factor product
equivalence, the nonidentity quotient element interchanges the two coordinates.
The formula is a consequence of factor functoriality and the trivial selected
stabilizer, not an external hypothesis.
-/
theorem nonidentity_actsBySwap_under_selectedProductEquiv
    (F : HenselianFactorFunctoriality P) (sec : C →ₐ[R] V)
    (ρ : Q →* (C ≃ₐ[R] C)) (q : Q) (hq : q ≠ 1)
    (hcard : Fintype.card Q = 2)
    (htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ;
      MulAction.IsPretransitive Q P.Index)
    (hIndex : letI := P.indexFintype; Fintype.card P.Index = 2) (x : C) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    let E := completedAlgebra_equiv_selectedFactor_prod F sec ρ q hq hcard htrans hIndex
    E (ρ q x) = Prod.swap (E x) := by
  unfold completedAlgebra_equiv_selectedFactor_prod;
  have hq_sq : ρ q * ρ q = 1 := by
    have hq_sq : q^2 = 1 := by
      rw [ ← hcard, pow_card_eq_one ];
    simpa [ sq ] using! congr_arg ρ hq_sq;
  have hq_sq : ∀ (x : C), P.factorProjection (F.factorPermutation (ρ q) (selectedFactorIndex sec)) (ρ q x) = (F.factorEquiv (ρ q) (selectedFactorIndex sec)) (P.factorProjection (selectedFactorIndex sec) x) := by
    -- Lean 4.31: `grind +suggestions` no longer finds the projection compatibility field.
    intro y; exact DFunLike.congr_fun (F.factorEquiv_comp_projection (ρ q) (selectedFactorIndex sec)) y
  simp +decide [ Prod.ext_iff, hq_sq ];
  convert congr_arg ( fun f => ( F.factorEquiv ( ρ q ) ( selectedFactorIndex sec ) ).symm f ) ( hq_sq ( ρ q x ) ) using 1;
  · simp +decide [ hq_sq ];
  · rw [ ← hq_sq ];
    have := ‹ρ q * ρ q = 1›; replace := congr_arg ( fun f => f x ) this; simp_all +decide [ mul_assoc, AlgEquiv.ext_iff ] ;

/-
**Actual order-two action dichotomy (§11–§12).**  For a finite normal domain
with fixed ring `R`, an actual two-element algebra action is either trivial (and
the algebra is the base, hence étale) or its induced fraction-field involution
constructs genuine quadratic generic-fibre data.  No quadratic data is assumed.
-/
theorem orderTwoAction_trivial_or_quadratic
    {E : Type*} [CommRing E] [IsDomain R] [IsDomain E] [Algebra R E]
    [FaithfulSMul R E]
    (ρ : Q →* (E ≃ₐ[R] E))
    (hInv : letI : MulSemiringAction Q E := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R E Q)
    (hcard : Fintype.card Q = 2)
    (hTwo : (2 : FractionRing R) ≠ 0) :
    Algebra.Etale R E ∨
      Nonempty (QuadraticGenericFiberData (R := R) (E := E)) := by
  by_cases htriv : ∀ q : Q, ∀ x : E, ρ q x = x;
  · left;
    convert oneFactor_isEtale_of_trivialAction (Q := Q) hInv htriv inferInstance;
  · obtain ⟨q, hq⟩ : ∃ q : Q, q ≠ 1 ∧ ∃ x : E, ρ q x ≠ x := by
      push_neg at htriv;
      obtain ⟨ q, x, hx ⟩ := htriv; exact ⟨ q, by rintro rfl; simp +decide at hx, x, hx ⟩ ;
    refine' Or.inr ⟨ QuadraticGenericFiberData.ofOrderTwoAut _ _ _ _ _ ⟩;
    exact ( IsFractionRing.fieldEquivOfAlgEquivHom ( A := R ) ( B := E ) ( FractionRing R ) ( FractionRing E ) ) ( ρ q );
    · have hq_inv : q * q = 1 := by
        have := eq_one_or_eq_of_card_two q hq.1 hcard ( q⁻¹ ) ; simp_all +decide [ mul_eq_one_iff_inv_eq ] ;
      have hq_inv : ρ q * ρ q = 1 := by
        rw [ ← map_mul, hq_inv, map_one ];
      simp_all +decide [ funext_iff, AlgEquiv.ext_iff ];
      intro y; exact (by
      induction y using Localization.induction_on ; aesop);
    · obtain ⟨ x, hx ⟩ := hq.2;
      refine' ⟨ algebraMap E ( FractionRing E ) x, _ ⟩;
      simp +decide [ IsFractionRing.fieldEquivOfAlgEquivHom, hx ];
    · intro y hy;
      -- Since $y$ is fixed by $\rho(q)$, it is also fixed by all elements of $Q$.
      have hy_fixed : ∀ g : Q, (IsFractionRing.fieldEquivOfAlgEquivHom (FractionRing R) (FractionRing E)) (ρ g) y = y := by
        intro g
        have hg : g = 1 ∨ g = q := by
          exact eq_one_or_eq_of_card_two q hq.1 hcard g;
        cases hg <;> simp_all +decide;
        simp +decide [ IsFractionRing.fieldEquivOfAlgEquiv ];
        try simp +decide [ IsFractionRing.ringEquivOfRingEquiv ];
        simp +decide [ IsLocalization.map ];
      -- Lean 4.31: supply the action instances up front instead of as `convert` goals.
      letI : MulSemiringAction Q E := MulSemiringAction.compHom _ ρ
      haveI : SMulCommClass Q R E := SMul.comp.smulCommClass ⇑ρ
      haveI : Algebra.IsInvariant R E Q := hInv
      have := isInvariant_fractionRing R E Q
      have hmem := this.isInvariant y (fun g => by
        have hg : MulSemiringAction.toAlgAut Q R E g = ρ g := by ext x; rfl
        convert hy_fixed g using 1
        show IsFractionRing.fieldEquivOfAlgEquivHom (A := R) (B := E) (FractionRing R)
            (FractionRing E) (MulSemiringAction.toAlgAut Q R E g) y = _
        rw [hg])
      first
        | exact hmem
        | (obtain ⟨a, ha⟩ := hmem; exact ⟨a, ha⟩)
    · convert hTwo using 1

/-- **Partial sectioned quadratic-normalization data (§13).**  This contains
exactly the source-faithful inputs available before horizontal parity: a DVR
target, normal finite selected domain, actual `R`-algebra section, vertical
uniformizer data, and actual quadratic generic fibre.  It deliberately contains
neither horizontal parity nor an étaleness conclusion. -/
structure PartialSectionedQuadraticNormalizationData
    (V R E : Type*)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E]
    [Algebra R V] [Algebra R E] [FaithfulSMul R E] where
  /-- The vertical prime of the completed base. -/
  uniformizerR : R
  /-- The vertical element is prime in the completed base. -/
  uniformizerR_prime : Prime uniformizerR
  /-- Its image under the actual base map is irreducible in the DVR. -/
  uniformizer_irreducible : Irreducible (algebraMap R V uniformizerR)
  /-- The selected factor is module-finite over the completed base. -/
  finite : Module.Finite R E
  /-- The selected factor is normal. -/
  normalE : IsIntegrallyClosed E
  /-- The actual algebra-valued section retained from the completed tensor algebra. -/
  sec : E →ₐ[R] V
  /-- The generic fibre obtained from the actual nontrivial order-two action. -/
  genericQuadratic : QuadraticGenericFiberData (R := R) (E := E)

/-- Adding horizontal parity turns the partial package into the already verified
actual sectioned quadratic-normalization data (§13). -/
noncomputable def PartialSectionedQuadraticNormalizationData.withHorizontalEven
    {V R E : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E]
    [Algebra R V] [Algebra R E] [FaithfulSMul R E]
    (D : PartialSectionedQuadraticNormalizationData V R E)
    (h : HorizontalEvenMultiplicity D.genericQuadratic.integralRepresentative
      D.uniformizerR) : ActualSectionedQuadraticNormalizationData V R E :=
  { uniformizerR := D.uniformizerR
    uniformizerR_prime := D.uniformizerR_prime
    uniformizer_irreducible := D.uniformizer_irreducible
    finite := D.finite
    normalE := D.normalE
    sec := D.sec
    genericQuadratic := D.genericQuadratic
    horizontalEven := h }

/-- **Completed-local selected-factor faithfulness from transitivity.**  The
local point chooses the factor, while structural transitivity and faithfulness
of the total finite algebra prove that the chosen factor is faithful. -/
theorem selectedFactor_faithful_of_pretransitive
    (F : HenselianFactorFunctoriality P)
    (ρ : Q →* (C ≃ₐ[R] C))
    (htrans :
      letI : MulAction Q P.Index := F.factorIndexAction ρ
      MulAction.IsPretransitive Q P.Index)
    (hfaithful : FaithfulSMul R C)
    (sec : C →ₐ[R] V) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    FaithfulSMul R (SelectedCompletedFactor (P := P) sec) :=
  factor_faithful_of_pretransitive F ρ htrans hfaithful _

/-
**Completed adjacent factor dichotomy (§12, primary target).**  Starting from
the actual order-two action, completed invariant identity, henselian factor
decomposition, functoriality, and section-selected factor, the selected factor is
either étale over the base or has an actual quadratic generic fibre.  The theorem
assumes neither the number of factors, a swap formula, triviality of the action,
nor quadratic data.
-/
theorem selectedCompletedAdjacent_trivial_or_quadratic
    (F : HenselianFactorFunctoriality P) (sec : C →ₐ[R] V)
    (N : ∀ j : P.Index, letI := P.factor_commRing j; IsDomain (P.Factor j))
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (hfaithful : FaithfulSMul R C)
    (hcard : Fintype.card Q = 2)
    (hTwo : (2 : FractionRing R) ≠ 0) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    letI : FaithfulSMul R (SelectedCompletedFactor (P := P) sec) :=
      selectedFactor_faithful_of_pretransitive F ρ
        (factorIndexAction_isPretransitive F ρ hInv hfaithful) hfaithful sec
    Algebra.Etale R (SelectedCompletedFactor (P := P) sec) ∨
      Nonempty (QuadraticGenericFiberData
        (R := R) (E := SelectedCompletedFactor (P := P) sec)) := by
  have h_nonempty_index : Nonempty P.Index := by
    by_contra h_empty_index
    have h_subsingleton : Subsingleton C := by
      convert P.decomposition.subsingleton;
      exact ⟨ fun f g => funext fun j => False.elim <| h_empty_index ⟨ j ⟩ ⟩
    have h_contra : (1 : C) = 0 := by
      exact Subsingleton.elim _ _
    exact absurd h_contra (by
    intro h; have := sec.map_one; simp_all +decide ;);
  have htrans : letI : MulAction Q P.Index := F.factorIndexAction ρ; MulAction.IsPretransitive Q P.Index := by
    apply factorIndexAction_isPretransitive F ρ hInv hfaithful;
  obtain h | h := factorIndex_card_eq_one_or_two F ρ hcard htrans;
  · convert orderTwoAction_trivial_or_quadratic ( selectedOneFactorAction sec ρ h ) ( selectedOneFactor_isInvariant sec ρ hInv h ) hcard hTwo;
    have hR_domain : IsDomain C := by
      have := oneFactorEquiv sec h;
      convert this.toMulEquiv.isDomain;
    exact IsDomain.of_faithfulSMul R C;
  · obtain ⟨ q, hq ⟩ := Fintype.exists_ne_of_one_lt_card ( by linarith : 1 < Fintype.card Q ) 1;
    have hswap : ∀ x : C, (completedAlgebra_equiv_selectedFactor_prod F sec ρ q hq hcard htrans h) (ρ q x) = Prod.swap ((completedAlgebra_equiv_selectedFactor_prod F sec ρ q hq hcard htrans h) x) := by
      apply nonidentity_actsBySwap_under_selectedProductEquiv;
    apply Or.inl;
    convert selectedFactor_isEtale_of_twoFactors ρ hInv q hq hcard ( completedAlgebra_equiv_selectedFactor_prod F sec ρ q hq hcard htrans h ) hswap ( selectedFactor_faithful_of_pretransitive F ρ htrans hfaithful sec ) using 1

end VasiuICM.Conditional