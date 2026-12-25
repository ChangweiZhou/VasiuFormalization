import RequestProject.Open.FlatSchematicClosureTarget
import RequestProject.Vasiu.ModularCurveGoodLattice
import RequestProject.Vasiu.StandardModularIntegralModels
import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.AffineGroupTransport
import RequestProject.Vasiu.StandardGL2BigCell

set_option backward.isDefEq.respectTransparency false

/-!
# The represented Zariski closure of the standard modular embedding

For a two-dimensional symplectic space, every linear automorphism is a
similitude of the standard alternating form, with multiplier its determinant.
Thus `GSp₂ = GL₂`.  This module uses the standard lattice basis to represent
the integral ambient similitude group by the fixed `GL₂/ℤ_(p)` model and then
constructs the schematic closure of the modular rational group inside it.

The generic subgroup is not stipulated to be the whole group: it is the
scheme-theoretic image ideal, namely the Hopf kernel of the actual represented
generic-fibre embedding.  The generic-fibre coordinate equivalence proves that
kernel is zero.  Flat generic-fibre density then proves that its contraction is
zero, so the resulting closed subgroup is literally the whole fixed integral
model.

This is the represented closure and model-identification half of Vasiu
§5.8.3(2).  It deliberately does not call flatness reductivity.  A genuine
SGA 3 reductivity theorem for this exact represented closure remains a
separate obligation.
-/

namespace VasiuICM
namespace StandardModularZariskiClosure

open scoped TensorProduct

open scoped Matrix

/-- The determinant identity over an arbitrary commutative ring: every
invertible two-by-two matrix rescales the standard alternating form by its
determinant. -/
theorem matrix_isSimilitudeWithFactor
    {A : Type} [CommRing A]
    (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    IsSimilitudeWithFactor (standardSymplecticOn A)
      ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv)
      (Matrix.GeneralLinearGroup.det g) := by
  intro x y
  simp only [standardSymplecticOn_apply]
  change
    ((g : Matrix (Fin 2) (Fin 2) A) *ᵥ x) 0 *
          ((g : Matrix (Fin 2) (Fin 2) A) *ᵥ y) 1 -
        ((g : Matrix (Fin 2) (Fin 2) A) *ᵥ x) 1 *
          ((g : Matrix (Fin 2) (Fin 2) A) *ᵥ y) 0 =
      (((Matrix.GeneralLinearGroup.det g : Aˣ) : A) *
        (x 0 * y 1 - x 1 * y 0))
  rw [show ((Matrix.GeneralLinearGroup.det g : Aˣ) : A) =
      (g : Matrix (Fin 2) (Fin 2) A).det by rfl,
    Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Points of represented `GL₂` over every algebra are the usual linear
automorphisms of the rank-two coordinate module. -/
noncomputable def pointsLinearEquiv
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A] :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A ≃*
      ((Fin 2 → A) ≃ₗ[A] (Fin 2 → A)) :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R).trans
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv A (Fin 2 → A)))

/-- The functorial point map from represented `GL₂` to standard rank-two
similitudes over an arbitrary algebra. -/
noncomputable def pointsToSimilitudes
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A] :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A →*
      similitudeGroup (standardSymplecticOn A) where
  toFun g := ⟨pointsLinearEquiv R A g, by
    let m := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R g
    refine ⟨Matrix.GeneralLinearGroup.det m, ?_⟩
    simpa [pointsLinearEquiv, m] using! matrix_isSimilitudeWithFactor m⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (pointsLinearEquiv R A)
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (pointsLinearEquiv R A) g h

/-- In rank two, represented `GL₂` and the standard similitude group agree on
points over every commutative base algebra. -/
theorem pointsToSimilitudes_bijective
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A] :
    Function.Bijective (pointsToSimilitudes R A) := by
  constructor
  · intro g h e
    apply (pointsLinearEquiv R A).injective
    exact congrArg Subtype.val e
  · intro g
    refine ⟨(pointsLinearEquiv R A).symm g.1, ?_⟩
    apply Subtype.ext
    exact (pointsLinearEquiv R A).apply_symm_apply g.1

/-- In symplectic rank two, the point-level modular embedding is onto, not
merely faithful. -/
theorem symplecticEmbedding_surjective :
    Function.Surjective ModularCurveGoodLattice.symplecticEmbedding := by
  intro g
  refine ⟨ModularCurveGoodLattice.pointsLinearEquiv.symm g.1, ?_⟩
  apply Subtype.ext
  exact ModularCurveGoodLattice.pointsLinearEquiv.apply_symm_apply g.1

/-- The standard rational `GL₂` points are exactly the rational similitudes of
the standard alternating plane. -/
theorem symplecticEmbedding_bijective :
    Function.Bijective ModularCurveGoodLattice.symplecticEmbedding :=
  ⟨ModularCurveGoodLattice.symplecticEmbedding_injective,
    symplecticEmbedding_surjective⟩

/-- The preceding bijectivity theorem at the exact embedding stored in the
modular good-lattice context. -/
theorem context_embedding_bijective (p : ℕ) (hp : p.Prime) :
    Function.Bijective (ModularCurveGoodLattice.context p hp).embedding.f :=
  symplecticEmbedding_bijective

/-- The fixed lattice coordinates identify the integral alternating form with
the standard rank-two form. -/
theorem latticeForm_eq_standard_in_coordinates
    (p : ℕ) (hp : p.Prime)
    (x y : ModularCurveGoodLattice.lattice p hp) :
    ModularCurveGoodLattice.latticeForm p hp x y =
      standardSymplecticOn (IntLocalizedAt p hp)
        (ModularCurveGoodLattice.latticeCoordinates p hp x)
        (ModularCurveGoodLattice.latticeCoordinates p hp y) :=
  rfl

/-- The represented integral rank-two similitude ambient, in the standard
lattice basis.  In rank two this is the fixed `GL₂/ℤ_(p)` model. -/
noncomputable abbrev integralSimilitudeGroup (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf (IntLocalizedAt p hp) :=
  (FixedStandardIntegralModelAtP.generalLinearTwo p hp).model

/-- The actual rational generic fibre of the represented integral ambient. -/
noncomputable abbrev genericSimilitudeGroup (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf ℚ :=
  (integralSimilitudeGroup p hp).genericFibre ℚ

/-- The represented modular embedding into the generic fibre of the integral
rank-two similitude group. -/
noncomputable def genericEmbedding (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom ModularCurveShimura.rationalGroup
      (genericSimilitudeGroup p hp) :=
  (FixedStandardIntegralModelAtP.generalLinearTwo p hp).genericFibreEquiv.toBialgHom

/-- The represented generic embedding is an isomorphism. -/
theorem genericEmbedding_isIsomorphism (p : ℕ) (hp : p.Prime) :
    (genericEmbedding p hp).IsIsomorphism :=
  (FixedStandardIntegralModelAtP.generalLinearTwo p hp).genericFibreEquiv.bijective

/-- The Hopf ideal of the scheme-theoretic image of the actual represented
generic embedding. -/
noncomputable def genericImageIdeal (p : ℕ) (hp : p.Prime) :
    HopfIdeal ℚ (genericSimilitudeGroup p hp).Coord :=
  HopfIdeal.kerOfSurjective (genericEmbedding p hp)
    (genericEmbedding_isIsomorphism p hp).2

/-- The actual generic image is the whole generic similitude group. -/
theorem genericImageIdeal_eq_bot (p : ℕ) (hp : p.Prime) :
    genericImageIdeal p hp = ⊥ := by
  apply HopfIdeal.ext
  rw [genericImageIdeal, HopfIdeal.kerOfSurjective_toIdeal]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    (genericEmbedding_isIsomorphism p hp).1

/-- The exact extension–contraction input defining the integral schematic
closure of the represented modular generic image. -/
noncomputable def input (p : ℕ) (hp : p.Prime) :
    GenericFibreSubgroupData where
  R := IntLocalizedAt p hp
  K := ℚ
  ambient := integralSimilitudeGroup p hp
  genericIdeal := genericImageIdeal p hp

/-- Flatness of the fixed integral model makes its coordinate algebra inject
into the rational generic fibre. -/
theorem toGeneric_injective (p : ℕ) (hp : p.Prime) :
    Function.Injective (input p hp).toGeneric := by
  change Function.Injective
    ((integralSimilitudeGroup p hp).toGenericFibre ℚ)
  letI : Module.Flat (IntLocalizedAt p hp)
      (integralSimilitudeGroup p hp).Coord :=
    FixedStandardIntegralModelAtP.model_flat
      (FixedStandardIntegralModelAtP.generalLinearTwo p hp)
  exact GenericFibreLocalization.incl_injective_of_flat ℚ
    (integralSimilitudeGroup p hp).Coord

/-- The contracted ideal defining the integral schematic closure is zero. -/
theorem contractedIdeal_eq_bot (p : ℕ) (hp : p.Prime) :
    (input p hp).contractedIdeal = ⊥ := by
  change Ideal.comap (RingHomClass.toRingHom (input p hp).toGeneric)
    (genericImageIdeal p hp).toIdeal = ⊥
  rw [genericImageIdeal_eq_bot]
  change RingHom.ker
    ((input p hp).toGeneric :
      (input p hp).ambient.Coord →+* (input p hp).genericGroup.Coord) = ⊥
  rw [← RingHom.injective_iff_ker_eq_bot]
  exact toGeneric_injective p hp

/-- The actual flat schematic-closure package over the Dedekind domain
`ℤ_(p)`. -/
noncomputable def closureData (p : ℕ) (hp : p.Prime) :
    FlatClosureGroupData (input p hp) := by
  letI : IsDedekindDomain (input p hp).R := by
    change IsDedekindDomain (IntLocalizedAt p hp)
    infer_instance
  exact (input p hp).flatClosureGroupDataOfDedekind

/-- The Hopf ideal of the represented integral closure is zero. -/
theorem closureHopfIdeal_eq_bot (p : ℕ) (hp : p.Prime) :
    (closureData p hp).toContractedClosureData.toHopfIdeal = ⊥ := by
  apply HopfIdeal.ext
  exact contractedIdeal_eq_bot p hp

/-- The represented modular Zariski closure is literally the whole fixed
integral rank-two similitude group as a closed subgroup. -/
theorem closureClosedSubgroup_eq_whole (p : ℕ) (hp : p.Prime) :
    (closureData p hp).toContractedClosureData.toClosedSubgroup =
      AffineGroupHopf.ClosedSubgroup.whole (integralSimilitudeGroup p hp) := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  exact closureHopfIdeal_eq_bot p hp

/-- The coordinate Hopf algebra of the actual closure is explicitly
isomorphic to the fixed integral `GL₂` coordinate Hopf algebra. -/
noncomputable def closureGroupEquiv (p : ℕ) (hp : p.Prime) :
    (closureData p hp).closureGroup.Coord ≃ₐc[IntLocalizedAt p hp]
      (integralSimilitudeGroup p hp).Coord :=
  (HopfIdeal.quotientCongrBialg (closureHopfIdeal_eq_bot p hp)).trans
    HopfIdeal.botQuotientBialgEquiv

/-- Every field-valued fibre of the exact represented modular closure is the
standard represented `GL₂` over that same field.  The first equivalence is
the scalar extension of `closureGroupEquiv`; the second is the canonical
base-change equivalence for the general-linear coordinate Hopf algebra.

This is the precise fibre identification needed by the remaining SGA 3
reductivity argument.  It does not use, or conclude, the legacy
weighted-root-generation predicate. -/
noncomputable def closureFibreEquiv
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    K ⊗[IntLocalizedAt p hp] (closureData p hp).closureGroup.Coord ≃ₐc[K]
      (GeneralLinearCoordinate.affineGroup (Fin 2) K).Coord := by
  letI : Algebra (input p hp).R K := by
    change Algebra (IntLocalizedAt p hp) K
    infer_instance
  letI : HopfAlgebra K
      (GeneralLinearCoordinate.Coordinate (Fin 2) K) :=
    GeneralLinearCoordinate.hopfAlgebra (Fin 2) K
  let eBase :
      K ⊗[IntLocalizedAt p hp] (closureData p hp).closureGroup.Coord ≃ₐ[K]
        K ⊗[IntLocalizedAt p hp] (integralSimilitudeGroup p hp).Coord :=
    Algebra.TensorProduct.congr
      (AlgEquiv.refl : K ≃ₐ[K] K)
      (closureGroupEquiv p hp).toAlgEquiv
  let eBaseBialg :
      K ⊗[IntLocalizedAt p hp] (closureData p hp).closureGroup.Coord ≃ₐc[K]
        K ⊗[IntLocalizedAt p hp] (integralSimilitudeGroup p hp).Coord :=
    BialgEquiv.ofBijective
      (AffineGroupHopf.Hom.baseChange K
        (closureGroupEquiv p hp).toBialgHom)
      (by
        have hcoe :
            ⇑(AffineGroupHopf.Hom.baseChange K
              (closureGroupEquiv p hp).toBialgHom) = ⇑eBase := rfl
        constructor
        · intro x y hxy
          apply eBase.injective
          exact hcoe ▸ hxy
        · intro y
          obtain ⟨x, hx⟩ := eBase.surjective y
          exact ⟨x, hcoe.symm ▸ hx⟩)
  exact eBaseBialg.trans
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) (IntLocalizedAt p hp) K)

/-- The determinant-one `SL₂/K` subgroup inside an actual field-valued fibre
of the represented modular closure.  It is obtained by transporting the
scheme-theoretic determinant kernel in standard represented `GL₂/K` through
`closureFibreEquiv`; hence it is a closed subgroup of the exact closure fibre,
not a separately chosen rank-one carrier. -/
noncomputable def closureFibreSpecialLinear
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    letI : Algebra (input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    ((closureData p hp).closureGroup.baseChange K).ClosedSubgroup := by
  exact AffineGroupHopf.ClosedSubgroup.transport
    (closureFibreEquiv p hp K).symm
    (StandardGL2RankOne.specialLinear K)

/-! ## The two roots inside the exact closure fibre -/

section ClosureFibreRoots

variable (p : ℕ) (hp : p.Prime)
variable (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K]

noncomputable local instance : Algebra (input p hp).R K := by
  change Algebra (IntLocalizedAt p hp) K
  infer_instance

/-- The standard upper root transported into the exact field-valued fibre of
the represented modular closure. -/
noncomputable def closureFibreUpperRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K)
      ((closureData p hp).closureGroup.baseChange K) :=
  AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    (GL2SplitReductive.upperRoot (R := K))

/-- The standard lower root transported into the exact field-valued fibre of
the represented modular closure. -/
noncomputable def closureFibreLowerRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K)
      ((closureData p hp).closureGroup.baseChange K) :=
  AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    (GL2SplitReductive.lowerRoot (R := K))

theorem closureFibreUpperRoot_kills_specialLinearIdeal
    (a : ((closureData p hp).closureGroup.baseChange K).Coord)
    (ha : a ∈ (closureFibreSpecialLinear p hp K).ideal.toIdeal) :
    closureFibreUpperRoot p hp K a = 0 := by
  rw [closureFibreSpecialLinear,
    AffineGroupHopf.ClosedSubgroup.transport_ideal] at ha
  have hle : Ideal.map (RingHomClass.toRingHom (closureFibreEquiv p hp K).symm.toAlgEquiv.toAlgHom)
      (StandardGL2RankOne.specialLinear K).ideal.toIdeal ≤
      RingHom.ker (RingHomClass.toRingHom (closureFibreUpperRoot p hp K)) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change GL2SplitReductive.upperRoot (R := K)
      ((closureFibreEquiv p hp K)
        ((closureFibreEquiv p hp K).symm x)) = 0
    rw [BialgEquiv.apply_symm_apply]
    exact StandardGL2RankOne.upperRoot_kills_specialLinearIdeal K x hx
  exact hle ha

theorem closureFibreLowerRoot_kills_specialLinearIdeal
    (a : ((closureData p hp).closureGroup.baseChange K).Coord)
    (ha : a ∈ (closureFibreSpecialLinear p hp K).ideal.toIdeal) :
    closureFibreLowerRoot p hp K a = 0 := by
  rw [closureFibreSpecialLinear,
    AffineGroupHopf.ClosedSubgroup.transport_ideal] at ha
  have hle : Ideal.map (RingHomClass.toRingHom (closureFibreEquiv p hp K).symm.toAlgEquiv.toAlgHom)
      (StandardGL2RankOne.specialLinear K).ideal.toIdeal ≤
      RingHom.ker (RingHomClass.toRingHom (closureFibreLowerRoot p hp K)) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change GL2SplitReductive.lowerRoot (R := K)
      ((closureFibreEquiv p hp K)
        ((closureFibreEquiv p hp K).symm x)) = 0
    rw [BialgEquiv.apply_symm_apply]
    exact StandardGL2RankOne.lowerRoot_kills_specialLinearIdeal K x hx
  exact hle ha

/-- The transported upper root factored through the actual `SL₂` subgroup
inside the exact closure fibre. -/
noncomputable def closureFibreUpperRootInSpecialLinear :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K)
      (closureFibreSpecialLinear p hp K).toAffineGroup :=
  (closureFibreSpecialLinear p hp K).factorMap
    (closureFibreUpperRoot p hp K)
    (closureFibreUpperRoot_kills_specialLinearIdeal p hp K)

/-- The transported lower root factored through the actual `SL₂` subgroup
inside the exact closure fibre. -/
noncomputable def closureFibreLowerRootInSpecialLinear :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K)
      (closureFibreSpecialLinear p hp K).toAffineGroup :=
  (closureFibreSpecialLinear p hp K).factorMap
    (closureFibreLowerRoot p hp K)
    (closureFibreLowerRoot_kills_specialLinearIdeal p hp K)

theorem closureFibreSpecialLinear_inclusion_comp_upperRoot :
    AffineGroupHopf.Hom.comp (closureFibreSpecialLinear p hp K).inclusion
      (closureFibreUpperRootInSpecialLinear p hp K) =
        closureFibreUpperRoot p hp K := by
  exact (closureFibreSpecialLinear p hp K).inclusion_comp_factorMap
    (closureFibreUpperRoot p hp K)
    (closureFibreUpperRoot_kills_specialLinearIdeal p hp K)

theorem closureFibreSpecialLinear_inclusion_comp_lowerRoot :
    AffineGroupHopf.Hom.comp (closureFibreSpecialLinear p hp K).inclusion
      (closureFibreLowerRootInSpecialLinear p hp K) =
        closureFibreLowerRoot p hp K := by
  exact (closureFibreSpecialLinear p hp K).inclusion_comp_factorMap
    (closureFibreLowerRoot p hp K)
    (closureFibreLowerRoot_kills_specialLinearIdeal p hp K)

/-! ## The coroot inside the exact closure fibre -/

/-- The standard represented coroot transported into the exact field-valued
fibre of the modular Zariski closure. -/
noncomputable def closureFibreCoroot :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      ((closureData p hp).closureGroup.baseChange K) :=
  AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    (StandardGL2RankOne.coroot K)

theorem closureFibreCoroot_kills_specialLinearIdeal
    (a : ((closureData p hp).closureGroup.baseChange K).Coord)
    (ha : a ∈ (closureFibreSpecialLinear p hp K).ideal.toIdeal) :
    closureFibreCoroot p hp K a = 0 := by
  rw [closureFibreSpecialLinear,
    AffineGroupHopf.ClosedSubgroup.transport_ideal] at ha
  have hle : Ideal.map (RingHomClass.toRingHom (closureFibreEquiv p hp K).symm.toAlgEquiv.toAlgHom)
      (StandardGL2RankOne.specialLinear K).ideal.toIdeal ≤
      RingHom.ker (RingHomClass.toRingHom (closureFibreCoroot p hp K)) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change StandardGL2RankOne.coroot K
      ((closureFibreEquiv p hp K)
        ((closureFibreEquiv p hp K).symm x)) = 0
    rw [BialgEquiv.apply_symm_apply]
    exact StandardGL2RankOne.coroot_kills_specialLinearIdeal K x hx
  exact hle ha

/-- The transported coroot factored through the actual determinant-one
subgroup inside the exact closure fibre. -/
noncomputable def closureFibreCorootInSpecialLinear :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      (closureFibreSpecialLinear p hp K).toAffineGroup :=
  (closureFibreSpecialLinear p hp K).factorMap
    (closureFibreCoroot p hp K)
    (closureFibreCoroot_kills_specialLinearIdeal p hp K)

theorem closureFibreSpecialLinear_inclusion_comp_coroot :
    AffineGroupHopf.Hom.comp (closureFibreSpecialLinear p hp K).inclusion
      (closureFibreCorootInSpecialLinear p hp K) =
        closureFibreCoroot p hp K := by
  exact (closureFibreSpecialLinear p hp K).inclusion_comp_factorMap
    (closureFibreCoroot p hp K)
    (closureFibreCoroot_kills_specialLinearIdeal p hp K)

/-! ## The Weyl/coroot relation in the exact closure fibre -/

section ClosureFibreRankOneRelation

variable {A : Type} [CommRing A] [Algebra K A]

noncomputable def closureFibreUpperImagePoint (x : A) :
    ((closureData p hp).closureGroup.baseChange K).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (closureFibreUpperRoot p hp K)
    (StandardGL2RankOne.additivePoint K x)

noncomputable def closureFibreLowerImagePoint (x : A) :
    ((closureData p hp).closureGroup.baseChange K).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (closureFibreLowerRoot p hp K)
    (StandardGL2RankOne.additivePoint K x)

noncomputable def closureFibreCorootImagePoint (t : Aˣ) :
    ((closureData p hp).closureGroup.baseChange K).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (closureFibreCoroot p hp K)
    (StandardGL2RankOne.multiplicativePoint K t)

theorem closureFibreUpperImagePoint_eq_map (x : A) :
    closureFibreUpperImagePoint p hp K x =
      AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreEquiv p hp K).toBialgHom
        (StandardGL2RankOne.upperImagePoint K x) := by
  change AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreUpperRoot p hp K)
      (StandardGL2RankOne.additivePoint K x) =
    AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreEquiv p hp K).toBialgHom
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (GL2SplitReductive.upperRoot (R := K))
        (StandardGL2RankOne.additivePoint K x))
  rw [← AffineGroupHopf.Hom.pointsMap_comp]
  rfl

theorem closureFibreLowerImagePoint_eq_map (x : A) :
    closureFibreLowerImagePoint p hp K x =
      AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreEquiv p hp K).toBialgHom
        (StandardGL2RankOne.lowerImagePoint K x) := by
  change AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreLowerRoot p hp K)
      (StandardGL2RankOne.additivePoint K x) =
    AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreEquiv p hp K).toBialgHom
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (GL2SplitReductive.lowerRoot (R := K))
        (StandardGL2RankOne.additivePoint K x))
  rw [← AffineGroupHopf.Hom.pointsMap_comp]
  rfl

theorem closureFibreCorootImagePoint_eq_map (t : Aˣ) :
    closureFibreCorootImagePoint p hp K t =
      AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreEquiv p hp K).toBialgHom
        (StandardGL2RankOne.corootImagePoint K t) := by
  change AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreCoroot p hp K)
      (StandardGL2RankOne.multiplicativePoint K t) =
    AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreEquiv p hp K).toBialgHom
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (StandardGL2RankOne.coroot K)
        (StandardGL2RankOne.multiplicativePoint K t))
  rw [← AffineGroupHopf.Hom.pointsMap_comp]
  rfl

/-- The upper-root coroot-conjugation identity transported to actual points
of the exact modular closure fibre. -/
theorem closureFibre_coroot_conjugates_upper_points
    (t : Aˣ) (x : A) :
    closureFibreCorootImagePoint p hp K t *
        closureFibreUpperImagePoint p hp K x *
        closureFibreCorootImagePoint p hp K (t⁻¹) =
      closureFibreUpperImagePoint p hp K ((t : A) ^ 2 * x) := by
  simp only [closureFibreUpperImagePoint_eq_map,
    closureFibreCorootImagePoint_eq_map]
  let φ :
      (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A →*
        ((closureData p hp).closureGroup.baseChange K).Points A :=
    AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreEquiv p hp K).toBialgHom
  change φ (StandardGL2RankOne.corootImagePoint K t) *
      φ (StandardGL2RankOne.upperImagePoint K x) *
      φ (StandardGL2RankOne.corootImagePoint K (t⁻¹)) =
    φ (StandardGL2RankOne.upperImagePoint K ((t : A) ^ 2 * x))
  calc
    _ = φ (StandardGL2RankOne.corootImagePoint K t *
          StandardGL2RankOne.upperImagePoint K x *
          StandardGL2RankOne.corootImagePoint K (t⁻¹)) := by
        rw [map_mul, map_mul]
    _ = _ := by rw [StandardGL2RankOne.coroot_conjugates_upper_points]

/-- The lower-root coroot-conjugation identity transported to actual points
of the exact modular closure fibre. -/
theorem closureFibre_coroot_conjugates_lower_points
    (t : Aˣ) (x : A) :
    closureFibreCorootImagePoint p hp K t *
        closureFibreLowerImagePoint p hp K x *
        closureFibreCorootImagePoint p hp K (t⁻¹) =
      closureFibreLowerImagePoint p hp K
        (((t⁻¹ : Aˣ) : A) ^ 2 * x) := by
  simp only [closureFibreLowerImagePoint_eq_map,
    closureFibreCorootImagePoint_eq_map]
  let φ :
      (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A →*
        ((closureData p hp).closureGroup.baseChange K).Points A :=
    AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreEquiv p hp K).toBialgHom
  change φ (StandardGL2RankOne.corootImagePoint K t) *
      φ (StandardGL2RankOne.lowerImagePoint K x) *
      φ (StandardGL2RankOne.corootImagePoint K (t⁻¹)) =
    φ (StandardGL2RankOne.lowerImagePoint K
      (((t⁻¹ : Aˣ) : A) ^ 2 * x))
  calc
    _ = φ (StandardGL2RankOne.corootImagePoint K t *
          StandardGL2RankOne.lowerImagePoint K x *
          StandardGL2RankOne.corootImagePoint K (t⁻¹)) := by
        rw [map_mul, map_mul]
    _ = _ := by rw [StandardGL2RankOne.coroot_conjugates_lower_points]

/-- The opposite-root Gauss decomposition transported to actual points of the
exact modular closure fibre, over the locus where `1 + u * v` is a unit. -/
theorem closureFibre_opposite_root_gauss_points
    (u v : A) (huv : IsUnit (1 + u * v)) :
    closureFibreUpperImagePoint p hp K u *
        closureFibreLowerImagePoint p hp K v =
      closureFibreLowerImagePoint p hp K
          (v * ((huv.unit⁻¹ : Aˣ) : A)) *
        closureFibreCorootImagePoint p hp K huv.unit *
        closureFibreUpperImagePoint p hp K
          (u * ((huv.unit⁻¹ : Aˣ) : A)) := by
  simp only [closureFibreUpperImagePoint_eq_map,
    closureFibreLowerImagePoint_eq_map,
    closureFibreCorootImagePoint_eq_map]
  let φ :
      (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A →*
        ((closureData p hp).closureGroup.baseChange K).Points A :=
    AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreEquiv p hp K).toBialgHom
  change φ (StandardGL2RankOne.upperImagePoint K u) *
      φ (StandardGL2RankOne.lowerImagePoint K v) =
    φ (StandardGL2RankOne.lowerImagePoint K
        (v * ((huv.unit⁻¹ : Aˣ) : A))) *
      φ (StandardGL2RankOne.corootImagePoint K huv.unit) *
      φ (StandardGL2RankOne.upperImagePoint K
        (u * ((huv.unit⁻¹ : Aˣ) : A)))
  calc
    _ = φ (StandardGL2RankOne.upperImagePoint K u *
          StandardGL2RankOne.lowerImagePoint K v) := by rw [map_mul]
    _ = φ (StandardGL2RankOne.lowerImagePoint K
            (v * ((huv.unit⁻¹ : Aˣ) : A)) *
          StandardGL2RankOne.corootImagePoint K huv.unit *
          StandardGL2RankOne.upperImagePoint K
            (u * ((huv.unit⁻¹ : Aˣ) : A))) := by
        rw [StandardGL2RankOne.opposite_root_gauss_points]
    _ = _ := by rw [map_mul, map_mul]

/-- The standard Weyl/coroot identity transported to actual points of the
exact modular closure fibre. -/
theorem closureFibre_weyl_coroot_relation_points (t : Aˣ) :
    closureFibreUpperImagePoint p hp K (t : A) *
        closureFibreLowerImagePoint p hp K (-((t⁻¹ : Aˣ) : A)) *
        closureFibreUpperImagePoint p hp K (t : A) =
      closureFibreCorootImagePoint p hp K t *
        (closureFibreUpperImagePoint p hp K (1 : A) *
          closureFibreLowerImagePoint p hp K (-1 : A) *
          closureFibreUpperImagePoint p hp K (1 : A)) := by
  simp only [closureFibreUpperImagePoint_eq_map,
    closureFibreLowerImagePoint_eq_map, closureFibreCorootImagePoint_eq_map]
  let φ :
      (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A →*
        ((closureData p hp).closureGroup.baseChange K).Points A :=
    AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreEquiv p hp K).toBialgHom
  change φ (StandardGL2RankOne.upperImagePoint K (t : A)) *
      φ (StandardGL2RankOne.lowerImagePoint K (-((t⁻¹ : Aˣ) : A))) *
      φ (StandardGL2RankOne.upperImagePoint K (t : A)) =
    φ (StandardGL2RankOne.corootImagePoint K t) *
      (φ (StandardGL2RankOne.upperImagePoint K (1 : A)) *
        φ (StandardGL2RankOne.lowerImagePoint K (-1 : A)) *
        φ (StandardGL2RankOne.upperImagePoint K (1 : A)))
  calc
    _ = φ (StandardGL2RankOne.upperImagePoint K (t : A) *
          StandardGL2RankOne.lowerImagePoint K (-((t⁻¹ : Aˣ) : A)) *
          StandardGL2RankOne.upperImagePoint K (t : A)) := by
        rw [map_mul, map_mul]
    _ = φ (StandardGL2RankOne.corootImagePoint K t *
          (StandardGL2RankOne.upperImagePoint K (1 : A) *
            StandardGL2RankOne.lowerImagePoint K (-1 : A) *
            StandardGL2RankOne.upperImagePoint K (1 : A))) := by
        rw [StandardGL2RankOne.weyl_coroot_relation_points]
    _ = _ := by rw [map_mul, map_mul, map_mul]

noncomputable def closureFibreUpperSpecialLinearPoint (x : A) :
    (closureFibreSpecialLinear p hp K).toAffineGroup.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (closureFibreUpperRootInSpecialLinear p hp K)
    (StandardGL2RankOne.additivePoint K x)

noncomputable def closureFibreLowerSpecialLinearPoint (x : A) :
    (closureFibreSpecialLinear p hp K).toAffineGroup.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (closureFibreLowerRootInSpecialLinear p hp K)
    (StandardGL2RankOne.additivePoint K x)

noncomputable def closureFibreCorootSpecialLinearPoint (t : Aˣ) :
    (closureFibreSpecialLinear p hp K).toAffineGroup.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (closureFibreCorootInSpecialLinear p hp K)
    (StandardGL2RankOne.multiplicativePoint K t)

theorem closureFibre_inclusion_upperSpecialLinearPoint (x : A) :
    AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreSpecialLinear p hp K).inclusion
        (closureFibreUpperSpecialLinearPoint p hp K x) =
      closureFibreUpperImagePoint p hp K x := by
  change AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreSpecialLinear p hp K).inclusion
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreUpperRootInSpecialLinear p hp K)
        (StandardGL2RankOne.additivePoint K x)) = _
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    closureFibreSpecialLinear_inclusion_comp_upperRoot]
  rfl

theorem closureFibre_inclusion_lowerSpecialLinearPoint (x : A) :
    AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreSpecialLinear p hp K).inclusion
        (closureFibreLowerSpecialLinearPoint p hp K x) =
      closureFibreLowerImagePoint p hp K x := by
  change AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreSpecialLinear p hp K).inclusion
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreLowerRootInSpecialLinear p hp K)
        (StandardGL2RankOne.additivePoint K x)) = _
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    closureFibreSpecialLinear_inclusion_comp_lowerRoot]
  rfl

theorem closureFibre_inclusion_corootSpecialLinearPoint (t : Aˣ) :
    AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreSpecialLinear p hp K).inclusion
        (closureFibreCorootSpecialLinearPoint p hp K t) =
      closureFibreCorootImagePoint p hp K t := by
  change AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreSpecialLinear p hp K).inclusion
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreCorootInSpecialLinear p hp K)
        (StandardGL2RankOne.multiplicativePoint K t)) = _
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    closureFibreSpecialLinear_inclusion_comp_coroot]
  rfl

/-- Transport a point of the exact modular closure fibre back to the standard
represented `GL₂` fibre through the proved bialgebra equivalence. -/
noncomputable def closureFibreToStandardPoint
    (g : ((closureData p hp).closureGroup.baseChange K).Points A) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (closureFibreEquiv p hp K).symm.toBialgHom g

theorem closureFibreToStandardPoint_upper (x : A) :
    closureFibreToStandardPoint p hp K
        (closureFibreUpperImagePoint p hp K x) =
      StandardGL2RankOne.upperImagePoint K x := by
  rw [closureFibreUpperImagePoint_eq_map]
  apply AffineGroupHopf.Points.ext
  intro a
  change StandardGL2RankOne.upperImagePoint K x
      ((closureFibreEquiv p hp K)
        ((closureFibreEquiv p hp K).symm a)) = _
  rw [BialgEquiv.apply_symm_apply]

theorem closureFibreToStandardPoint_lower (x : A) :
    closureFibreToStandardPoint p hp K
        (closureFibreLowerImagePoint p hp K x) =
      StandardGL2RankOne.lowerImagePoint K x := by
  rw [closureFibreLowerImagePoint_eq_map]
  apply AffineGroupHopf.Points.ext
  intro a
  change StandardGL2RankOne.lowerImagePoint K x
      ((closureFibreEquiv p hp K)
        ((closureFibreEquiv p hp K).symm a)) = _
  rw [BialgEquiv.apply_symm_apply]

theorem closureFibreToStandardPoint_coroot (t : Aˣ) :
    closureFibreToStandardPoint p hp K
        (closureFibreCorootImagePoint p hp K t) =
      StandardGL2RankOne.corootImagePoint K t := by
  rw [closureFibreCorootImagePoint_eq_map]
  apply AffineGroupHopf.Points.ext
  intro a
  change StandardGL2RankOne.corootImagePoint K t
      ((closureFibreEquiv p hp K)
        ((closureFibreEquiv p hp K).symm a)) = _
  rw [BialgEquiv.apply_symm_apply]

/-- The standard matrix attached to an actual point of the determinant-one
subgroup inside the exact modular closure fibre. -/
noncomputable def closureFibreSpecialLinearMatrix
    (g : (closureFibreSpecialLinear p hp K).toAffineGroup.Points A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
    (closureFibreToStandardPoint p hp K
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreSpecialLinear p hp K).inclusion g))

/-- Transporting an actual point of the exact closure-fibre determinant
kernel gives a point of standard represented `SL₂`, proved from the mapped
Hopf ideal. -/
theorem closureFibreSpecialLinear_standard_mem
    (g : (closureFibreSpecialLinear p hp K).toAffineGroup.Points A) :
    closureFibreToStandardPoint p hp K
        (AffineGroupHopf.Hom.pointsMap (A := A)
          (closureFibreSpecialLinear p hp K).inclusion g) ∈
      (StandardGL2RankOne.specialLinear K).points A := by
  let q := AffineGroupHopf.Hom.pointsMap (A := A)
    (closureFibreSpecialLinear p hp K).inclusion g
  apply (AffineGroupHopf.ClosedSubgroup.mem_points_iff
    (StandardGL2RankOne.specialLinear K)
    (closureFibreToStandardPoint p hp K q)).mpr
  intro a ha
  have hq : q ∈ (closureFibreSpecialLinear p hp K).points A := ⟨g, rfl⟩
  have hann := ((closureFibreSpecialLinear p hp K).mem_points_iff q).mp hq
  apply hann ((closureFibreEquiv p hp K).symm a)
  rw [closureFibreSpecialLinear,
    AffineGroupHopf.ClosedSubgroup.transport_ideal]
  exact Ideal.mem_map_of_mem
    (RingHomClass.toRingHom (closureFibreEquiv p hp K).symm.toAlgEquiv.toAlgHom) ha

theorem closureFibreSpecialLinearMatrix_det
    (g : (closureFibreSpecialLinear p hp K).toAffineGroup.Points A) :
    Matrix.det
      (closureFibreSpecialLinearMatrix p hp K g : Matrix (Fin 2) (Fin 2) A) = 1 := by
  let q := closureFibreToStandardPoint p hp K
    (AffineGroupHopf.Hom.pointsMap (A := A)
      (closureFibreSpecialLinear p hp K).inclusion g)
  have hmem := closureFibreSpecialLinear_standard_mem p hp K g
  have hdet := (StandardGL2RankOne.mem_specialLinear_points_iff K q).mp hmem
  have hval := congrArg
    (fun z : (AffineGroupHopf.multiplicativeGroup K).Points A =>
      z (LaurentPolynomial.T 1)) hdet
  change q (StandardGL2RankOne.determinantAlgHom K (LaurentPolynomial.T 1)) =
    algebraMap K A
      (Coalgebra.counit (R := K) (A := LaurentPolynomial K)
        (LaurentPolynomial.T 1)) at hval
  rw [StandardGL2RankOne.determinantAlgHom_T, zpow_one,
    StandardGL2RankOne.determinantUnit_val,
    LaurentPolynomial.counit_T, map_one] at hval
  change Matrix.det (GeneralLinearCoordinate.matrixOfPoint (Fin 2) K q) = 1
  rw [GeneralLinearCoordinate.det_matrixOfPoint]
  exact hval

/-- The rank-one big cell at the exact dependent closure-fibre index.  Every
actual point of the transported `SL₂` whose upper-left standard matrix entry
is a unit factors through the transported lower root, coroot, and upper root,
with explicit recovered parameters. -/
theorem closureFibreSpecialLinear_bigCell_factorization
    (g : (closureFibreSpecialLinear p hp K).toAffineGroup.Points A)
    (ha : IsUnit (closureFibreSpecialLinearMatrix p hp K g 0 0)) :
    g =
      closureFibreLowerSpecialLinearPoint p hp K
          (closureFibreSpecialLinearMatrix p hp K g 1 0 *
            ((ha.unit⁻¹ : Aˣ) : A)) *
        closureFibreCorootSpecialLinearPoint p hp K ha.unit *
        closureFibreUpperSpecialLinearPoint p hp K
          (closureFibreSpecialLinearMatrix p hp K g 0 1 *
            ((ha.unit⁻¹ : Aˣ) : A)) := by
  apply (closureFibreSpecialLinear p hp K).inclusion_pointsMap_injective A
  let ψ : AffineGroupHopf.Hom
      ((closureData p hp).closureGroup.baseChange K)
      (GeneralLinearCoordinate.affineGroup (Fin 2) K) :=
    (closureFibreEquiv p hp K).symm.toBialgHom
  have hψ : ψ.IsIsomorphism :=
    (closureFibreEquiv p hp K).symm.bijective
  apply (hψ.pointsMulEquiv A).injective
  simp only [map_mul]
  simp only [closureFibre_inclusion_lowerSpecialLinearPoint,
    closureFibre_inclusion_corootSpecialLinearPoint,
    closureFibre_inclusion_upperSpecialLinearPoint]
  change closureFibreToStandardPoint p hp K
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (closureFibreSpecialLinear p hp K).inclusion g) =
    closureFibreToStandardPoint p hp K
        (closureFibreLowerImagePoint p hp K
          (closureFibreSpecialLinearMatrix p hp K g 1 0 *
            ((ha.unit⁻¹ : Aˣ) : A))) *
      closureFibreToStandardPoint p hp K
        (closureFibreCorootImagePoint p hp K ha.unit) *
      closureFibreToStandardPoint p hp K
        (closureFibreUpperImagePoint p hp K
          (closureFibreSpecialLinearMatrix p hp K g 0 1 *
            ((ha.unit⁻¹ : Aˣ) : A)))
  rw [closureFibreToStandardPoint_lower,
    closureFibreToStandardPoint_coroot, closureFibreToStandardPoint_upper]
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [StandardGL2RankOne.lowerImagePoint_matrix,
    StandardGL2RankOne.corootImagePoint_matrix,
    StandardGL2RankOne.upperImagePoint_matrix]
  have hmul : closureFibreSpecialLinearMatrix p hp K g 0 0 *
      ((ha.unit⁻¹ : Aˣ) : A) = 1 :=
    (congrArg (fun x : A => x * ((ha.unit⁻¹ : Aˣ) : A))
      ha.unit_spec).symm.trans (Units.mul_inv ha.unit)
  have hinvmul : ((ha.unit⁻¹ : Aˣ) : A) *
      closureFibreSpecialLinearMatrix p hp K g 0 0 = 1 :=
    (congrArg (fun x : A => ((ha.unit⁻¹ : Aˣ) : A) * x)
      ha.unit_spec).symm.trans (Units.inv_mul ha.unit)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [StandardGL2RankOne.lowerPointMatrix,
      StandardGL2RankOne.corootPointMatrix,
      StandardGL2RankOne.upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    exact ha.unit_spec.symm
  · simp [StandardGL2RankOne.lowerPointMatrix,
      StandardGL2RankOne.corootPointMatrix,
      StandardGL2RankOne.upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      closureFibreSpecialLinearMatrix p hp K g 0 1 =
          1 * closureFibreSpecialLinearMatrix p hp K g 0 1 := by rw [one_mul]
      _ = (closureFibreSpecialLinearMatrix p hp K g 0 0 *
            ((ha.unit⁻¹ : Aˣ) : A)) *
          closureFibreSpecialLinearMatrix p hp K g 0 1 := by rw [hmul]
      _ = closureFibreSpecialLinearMatrix p hp K g 0 0 *
          (closureFibreSpecialLinearMatrix p hp K g 0 1 *
            ((ha.unit⁻¹ : Aˣ) : A)) := by ring
  · simp [StandardGL2RankOne.lowerPointMatrix,
      StandardGL2RankOne.corootPointMatrix,
      StandardGL2RankOne.upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      closureFibreSpecialLinearMatrix p hp K g 1 0 =
          closureFibreSpecialLinearMatrix p hp K g 1 0 * 1 := by rw [mul_one]
      _ = closureFibreSpecialLinearMatrix p hp K g 1 0 *
          (((ha.unit⁻¹ : Aˣ) : A) *
            closureFibreSpecialLinearMatrix p hp K g 0 0) := by rw [hinvmul]
      _ = _ := by ring
  · simp [StandardGL2RankOne.lowerPointMatrix,
      StandardGL2RankOne.corootPointMatrix,
      StandardGL2RankOne.upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    have hdet := closureFibreSpecialLinearMatrix_det p hp K g
    rw [Matrix.det_fin_two] at hdet
    have had : closureFibreSpecialLinearMatrix p hp K g 0 0 *
          closureFibreSpecialLinearMatrix p hp K g 1 1 =
        1 + closureFibreSpecialLinearMatrix p hp K g 0 1 *
          closureFibreSpecialLinearMatrix p hp K g 1 0 := by
      linear_combination hdet
    have hc : closureFibreSpecialLinearMatrix p hp K g 1 0 =
        closureFibreSpecialLinearMatrix p hp K g 1 0 *
          (((ha.unit⁻¹ : Aˣ) : A) *
            closureFibreSpecialLinearMatrix p hp K g 0 0) := by
      calc
        closureFibreSpecialLinearMatrix p hp K g 1 0 =
            closureFibreSpecialLinearMatrix p hp K g 1 0 * 1 := by rw [mul_one]
        _ = _ := by rw [hinvmul]
    calc
      closureFibreSpecialLinearMatrix p hp K g 1 1 =
          1 * closureFibreSpecialLinearMatrix p hp K g 1 1 := by rw [one_mul]
      _ = (closureFibreSpecialLinearMatrix p hp K g 0 0 *
            ((ha.unit⁻¹ : Aˣ) : A)) *
          closureFibreSpecialLinearMatrix p hp K g 1 1 := by rw [hmul]
      _ = (closureFibreSpecialLinearMatrix p hp K g 0 0 *
            closureFibreSpecialLinearMatrix p hp K g 1 1) *
          ((ha.unit⁻¹ : Aˣ) : A) := by ring
      _ = (1 + closureFibreSpecialLinearMatrix p hp K g 0 1 *
            closureFibreSpecialLinearMatrix p hp K g 1 0) *
          ((ha.unit⁻¹ : Aˣ) : A) := by rw [had]
      _ = closureFibreSpecialLinearMatrix p hp K g 1 0 *
            (closureFibreSpecialLinearMatrix p hp K g 0 1 *
              ((ha.unit⁻¹ : Aˣ) : A)) +
          ((ha.unit⁻¹ : Aˣ) : A) := by ring
      _ = (closureFibreSpecialLinearMatrix p hp K g 1 0 *
              (((ha.unit⁻¹ : Aˣ) : A) *
                closureFibreSpecialLinearMatrix p hp K g 0 0)) *
            (closureFibreSpecialLinearMatrix p hp K g 0 1 *
              ((ha.unit⁻¹ : Aˣ) : A)) +
          ((ha.unit⁻¹ : Aˣ) : A) := by rw [← hc]
      _ = _ := by ring

/-- The weight-`2` coroot-conjugation relation inside the actual transported
determinant-one subgroup of the exact closure fibre. -/
theorem closureFibreSpecialLinear_coroot_conjugates_upper
    (t : Aˣ) (x : A) :
    closureFibreCorootSpecialLinearPoint p hp K t *
        closureFibreUpperSpecialLinearPoint p hp K x *
        closureFibreCorootSpecialLinearPoint p hp K (t⁻¹) =
      closureFibreUpperSpecialLinearPoint p hp K ((t : A) ^ 2 * x) := by
  apply (closureFibreSpecialLinear p hp K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [closureFibre_inclusion_upperSpecialLinearPoint,
    closureFibre_inclusion_corootSpecialLinearPoint]
  exact closureFibre_coroot_conjugates_upper_points p hp K t x

/-- The weight-`-2` coroot-conjugation relation inside the actual transported
determinant-one subgroup of the exact closure fibre. -/
theorem closureFibreSpecialLinear_coroot_conjugates_lower
    (t : Aˣ) (x : A) :
    closureFibreCorootSpecialLinearPoint p hp K t *
        closureFibreLowerSpecialLinearPoint p hp K x *
        closureFibreCorootSpecialLinearPoint p hp K (t⁻¹) =
      closureFibreLowerSpecialLinearPoint p hp K
        (((t⁻¹ : Aˣ) : A) ^ 2 * x) := by
  apply (closureFibreSpecialLinear p hp K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [closureFibre_inclusion_lowerSpecialLinearPoint,
    closureFibre_inclusion_corootSpecialLinearPoint]
  exact closureFibre_coroot_conjugates_lower_points p hp K t x

/-- The opposite-root Gauss decomposition inside the actual transported
determinant-one subgroup of the exact closure fibre. -/
theorem closureFibreSpecialLinear_opposite_root_gauss
    (u v : A) (huv : IsUnit (1 + u * v)) :
    closureFibreUpperSpecialLinearPoint p hp K u *
        closureFibreLowerSpecialLinearPoint p hp K v =
      closureFibreLowerSpecialLinearPoint p hp K
          (v * ((huv.unit⁻¹ : Aˣ) : A)) *
        closureFibreCorootSpecialLinearPoint p hp K huv.unit *
        closureFibreUpperSpecialLinearPoint p hp K
          (u * ((huv.unit⁻¹ : Aˣ) : A)) := by
  apply (closureFibreSpecialLinear p hp K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [closureFibre_inclusion_upperSpecialLinearPoint,
    closureFibre_inclusion_lowerSpecialLinearPoint,
    closureFibre_inclusion_corootSpecialLinearPoint]
  exact closureFibre_opposite_root_gauss_points p hp K u v huv

/-- The Weyl/coroot relation inside the actual determinant-one subgroup of
the exact field-valued modular closure fibre. -/
theorem closureFibreSpecialLinear_weyl_coroot_relation (t : Aˣ) :
    closureFibreUpperSpecialLinearPoint p hp K (t : A) *
        closureFibreLowerSpecialLinearPoint p hp K
          (-((t⁻¹ : Aˣ) : A)) *
        closureFibreUpperSpecialLinearPoint p hp K (t : A) =
      closureFibreCorootSpecialLinearPoint p hp K t *
        (closureFibreUpperSpecialLinearPoint p hp K (1 : A) *
          closureFibreLowerSpecialLinearPoint p hp K (-1 : A) *
          closureFibreUpperSpecialLinearPoint p hp K (1 : A)) := by
  apply (closureFibreSpecialLinear p hp K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [closureFibre_inclusion_upperSpecialLinearPoint,
    closureFibre_inclusion_lowerSpecialLinearPoint,
    closureFibre_inclusion_corootSpecialLinearPoint]
  exact closureFibre_weyl_coroot_relation_points p hp K t

end ClosureFibreRankOneRelation

end ClosureFibreRoots

/-! ## The principal big cell in the exact closure fibre -/

namespace ClosureFibreBigCellCoordinate

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
variable (p : ℕ) (hp : p.Prime)
variable (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K]

noncomputable local instance : Algebra (input p hp).R K := by
  change Algebra (IntLocalizedAt p hp) K
  infer_instance

/-- The coordinate algebra of the exact determinant-one subgroup, written
directly as the quotient by the determinant-kernel Hopf ideal transported
through the actual closure-fibre equivalence. -/
abbrev Coord :=
  ((closureData p hp).closureGroup.baseChange K).Coord ⧸
    Ideal.map
      (RingHomClass.toRingHom (closureFibreEquiv p hp K).symm.toAlgEquiv.toAlgHom)
      (StandardGL2RankOne.specialLinear K).ideal.toIdeal

/-- The quotient-coordinate equivalence defining the exact transported
determinant-one subgroup, stated directly on its mapped Hopf ideal. -/
noncomputable def specialLinearCoordEquiv :
    (StandardGL2RankOne.specialLinear K).toAffineGroup.Coord ≃ₐ[K]
      Coord p hp K := by
  apply Ideal.quotientEquivAlg
    (StandardGL2RankOne.specialLinear K).ideal.toIdeal
    (Ideal.map
      (RingHomClass.toRingHom (closureFibreEquiv p hp K).symm.toAlgEquiv.toAlgHom)
      (StandardGL2RankOne.specialLinear K).ideal.toIdeal)
    (closureFibreEquiv p hp K).symm.toAlgEquiv
  rfl

/-- The upper-left coordinate on the exact transported determinant-one
subgroup. -/
noncomputable def upperLeft : Coord p hp K :=
  specialLinearCoordEquiv p hp K
    (StandardGL2RankOne.BigCellCoordinate.upperLeft K)

/-- Transport of the standard principal localization through the exact
closure-fibre coordinate equivalence. -/
noncomputable def localizationEquiv :
    Localization.Away (StandardGL2RankOne.BigCellCoordinate.upperLeft K) ≃ₐ[K]
      Localization.Away (upperLeft p hp K) := by
  apply IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers
      (StandardGL2RankOne.BigCellCoordinate.upperLeft K))
    (T := Submonoid.powers (upperLeft p hp K))
    (Localization.Away (StandardGL2RankOne.BigCellCoordinate.upperLeft K))
    (Localization.Away (upperLeft p hp K))
    (specialLinearCoordEquiv p hp K)
  rw [Submonoid.map_powers, upperLeft]

/-- The principal big-cell coordinate theorem at the exact dependent modular
closure-fibre index:
`O(SL₂_closure)[a⁻¹] ≅ K[l,t,t⁻¹,u]`. -/
noncomputable def bigCellAlgEquiv :
    Localization.Away (upperLeft p hp K) ≃ₐ[K]
      StandardGL2RankOne.BigCellCoordinate.BC K :=
  (localizationEquiv p hp K).symm.trans
    (StandardGL2RankOne.BigCellCoordinate.bigCellAlgEquiv K)

/-- The mapped-ideal quotient above is definitionally the coordinate algebra
of the named determinant-one subgroup at the exact closure-fibre index. -/
theorem coord_eq_closureFibreSpecialLinear :
    Coord p hp K =
      (closureFibreSpecialLinear p hp K).toAffineGroup.Coord := by
  rfl

/-- The upper-left coordinate in the coordinate algebra of the named exact
closure-fibre determinant-one subgroup. -/
noncomputable def closureFibreUpperLeft :
    (closureFibreSpecialLinear p hp K).toAffineGroup.Coord :=
  upperLeft p hp K

/-- The principal big-cell coordinate theorem with the named exact dependent
closure-fibre subgroup in its type. -/
noncomputable def closureFibreBigCellAlgEquiv :
    Localization.Away (closureFibreUpperLeft p hp K) ≃ₐ[K]
      StandardGL2RankOne.BigCellCoordinate.BC K :=
  bigCellAlgEquiv p hp K

/- The exact transported determinant-one fibre has integral coordinate
   algebra, by the prime determinant-hypersurface presentation of standard
   represented `SL₂`. -/
theorem coord_isDomain : IsDomain (Coord p hp K) := by
  letI : IsDomain
      (StandardGL2RankOne.BigCellCoordinate.S K) :=
    StandardGL2RankOne.BigCellCoordinate.coord_isDomain K
  exact MulEquiv.isDomain
    (StandardGL2RankOne.BigCellCoordinate.S K)
    (specialLinearCoordEquiv p hp K).symm.toRingEquiv.toMulEquiv

/- The principal coordinate remains nonzero after transport to the exact
   determinant-one subgroup of the modular closure fibre. -/
theorem upperLeft_ne_zero : upperLeft p hp K ≠ 0 := by
  intro h
  have hc := congrArg (specialLinearCoordEquiv p hp K).symm h
  rw [upperLeft, (specialLinearCoordEquiv p hp K).symm_apply_apply,
    map_zero] at hc
  exact StandardGL2RankOne.BigCellCoordinate.upperLeft_ne_zero K hc

/- Algebraic schematic density at the exact dependent modular index:
   restriction of regular functions to the principal big cell is injective. -/
theorem localization_algebraMap_injective :
    Function.Injective
      (algebraMap (Coord p hp K)
        (Localization.Away (upperLeft p hp K))) := by
  letI : IsDomain (Coord p hp K) := coord_isDomain p hp K
  exact IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (upperLeft_ne_zero p hp K))

end ClosureFibreBigCellCoordinate

/-! ## Smoothness and connected geometric fibres -/

/-- The represented `GL₂` model is smooth over an arbitrary commutative
base.  Its coordinate algebra is a principal localization of the polynomial
algebra in the four matrix entries, so smoothness follows by composition of
polynomial smoothness with localization smoothness. -/
theorem generalLinearTwo_isSmooth
    (R : Type) [CommRing R] :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).IsSmooth := by
  letI : Algebra.Smooth R (MvPolynomial (Fin 2 × Fin 2) R) :=
    ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth (MvPolynomial (Fin 2 × Fin 2) R)
      (GeneralLinearCoordinate.Coordinate (Fin 2) R) :=
    Algebra.Smooth.of_isLocalization_Away
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) R)
  exact Algebra.Smooth.comp R (MvPolynomial (Fin 2 × Fin 2) R)
    (GeneralLinearCoordinate.Coordinate (Fin 2) R)

/-- The actual represented modular closure is smooth over `ℤ_(p)`, by
transport from the fixed `GL₂/ℤ_(p)` coordinate algebra. -/
theorem closureGroup_isSmooth (p : ℕ) (hp : p.Prime) :
    (closureData p hp).closureGroup.IsSmooth := by
  letI : Algebra.Smooth (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
    generalLinearTwo_isSmooth (IntLocalizedAt p hp)
  letI : Algebra.Smooth (IntLocalizedAt p hp)
      (integralSimilitudeGroup p hp).Coord := by
    change Algebra.Smooth (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp))
    infer_instance
  change Algebra.Smooth (IntLocalizedAt p hp)
    (closureData p hp).closureGroup.Coord
  exact Algebra.Smooth.of_equiv (closureGroupEquiv p hp).symm.toAlgEquiv

/-- Every field-valued fibre of represented `GL₂` is connected.  After
base change its coordinate algebra is the localization of a polynomial domain
at the nonzero universal determinant, hence its prime spectrum is irreducible
and therefore connected. -/
theorem generalLinearTwo_hasConnectedFibres
    (R : Type) [CommRing R] :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).HasConnectedFibres := by
  intro K _ _
  let e := GeneralLinearCoordinate.coordinateBaseChangeEquiv (Fin 2) R K
  let hspec : PrimeSpectrum
        (K ⊗[R] GeneralLinearCoordinate.Coordinate (Fin 2) R) ≃ₜ
      PrimeSpectrum (GeneralLinearCoordinate.Coordinate (Fin 2) K) :=
    PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv
  letI : IsDomain (GeneralLinearCoordinate.Coordinate (Fin 2) K) := by
    change IsDomain (Localization.Away
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
    exact IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
      (S := Localization.Away
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        GL2SplitReductive.universalDeterminant_ne_zero)
  letI : IrreducibleSpace
      (PrimeSpectrum (GeneralLinearCoordinate.Coordinate (Fin 2) K)) :=
    PrimeSpectrum.irreducibleSpace
  letI : ConnectedSpace
      (PrimeSpectrum (GeneralLinearCoordinate.Coordinate (Fin 2) K)) :=
    IrreducibleSpace.connectedSpace _
  exact hspec.symm.surjective.connectedSpace hspec.symm.continuous

/-- The actual represented modular closure has connected geometric fibres,
transported from the fixed `GL₂/ℤ_(p)` model through the exact coordinate
bialgebra equivalence. -/
theorem closureGroup_hasConnectedFibres (p : ℕ) (hp : p.Prime) :
    (closureData p hp).closureGroup.HasConnectedFibres := by
  exact AffineGroupHopf.HasConnectedFibres.of_coordAlgEquiv
    (generalLinearTwo_hasConnectedFibres (IntLocalizedAt p hp))
    (closureGroupEquiv p hp).symm.toAlgEquiv

/-- The actual closure inherits the exact fixed-standard-model
identification, not merely an equality of underlying carrier types. -/
noncomputable def closureStandardModel (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelIdentification p hp
      (closureData p hp).closureGroup where
  kind :=
    (FixedStandardIntegralModelAtP.generalLinearTwo p hp).standardModel.kind
  coordEquiv := (closureGroupEquiv p hp).trans
    (FixedStandardIntegralModelAtP.generalLinearTwo p hp).standardModel.coordEquiv

/-- Flatness of the actual closure, kept explicitly separate from
reductivity. -/
theorem closureGroup_isFlat (p : ℕ) (hp : p.Prime) :
    (closureData p hp).closureGroup.IsFlat :=
  (closureStandardModel p hp).isFlat

/-- The represented generic embedding is bijective on points after every
commutative `ℚ`-algebra base change. -/
theorem genericEmbedding_points_bijective
    (p : ℕ) (hp : p.Prime) (A : Type) [CommRing A] [Algebra ℚ A] :
    Function.Bijective
      (AffineGroupHopf.Hom.pointsMap (A := A) (genericEmbedding p hp)) := by
  exact (genericEmbedding_isIsomorphism p hp).pointsMulEquiv A |>.bijective

end StandardModularZariskiClosure
end VasiuICM
