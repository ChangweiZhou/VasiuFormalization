/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from P2M/Sol/S_NeronModelInfra_exists_hom_isIso_smoothnessDefect_add_one_le_of_smooth_pullback_snd.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 9d55a20d8952473fef80def4347ec1aa2d6c7ea0.
Modified 2026-10-09: split prerequisite chart/invariance lemmas from the geometric
assembly, selected imports; all mathematical hypotheses retained.
See Anthropic/{LICENSE,NOTICE,NOS_GEOMETRIC_DEFECT_DROP_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicSmoothnessDefectZero
import RequestProject.Reuse.AnthropicSmoothLocusFlatDescent
import RequestProject.Reuse.AnthropicWeakModelFamily
import Mathlib.AlgebraicGeometry.Noetherian

set_option autoImplicit false

attribute [local instance]
  AnthropicSmoothnessDefectGeometry.locallyOfFinitePresentation_of_noetherian


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

universe v w

open TensorProduct IsLocalRing

noncomputable section

namespace NeronSmootheningDrop

theorem length_torsion_eq_of_equiv {S : Type u} [CommRing S] {M : Type v} {M' : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') :
    Module.length S (Submodule.torsion S M) = Module.length S (Submodule.torsion S M') := by
  have : (Submodule.torsion S M).map (e : M →ₗ[S] M') = Submodule.torsion S M' := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      refine ⟨a, ?_⟩
      change (a : S) • (e : M →ₗ[S] M') x = 0
      change (a : S) • x = 0 at ha
      rw [← map_smul, ha, map_zero]
    · rintro ⟨a, ha⟩
      refine ⟨e.symm y, ⟨a, ?_⟩, by simp⟩
      change (a : S) • e.symm y = 0
      change (a : S) • y = 0 at ha
      rw [← map_smul, ha, map_zero]
  rw [← this]
  exact (e.submoduleMap (Submodule.torsion S M)).length_eq

section Invariance

open TensorProduct

theorem smoothnessDefect_comp_eq {R : Type u} [CommRing R] {U X : Scheme.{u}} (g : U ⟶ X)
    (f : X ⟶ Spec (CommRingCat.of R)) {R' : Type u} [CommRing R'] [IsLocalRing R']
    (a : Spec (CommRingCat.of R') ⟶ U) [IsIso (g.stalkMap (a (IsLocalRing.closedPoint R')))] :
    smoothnessDefect (g ≫ f) a = smoothnessDefect f (a ≫ g) := by
  rw [smoothnessDefect_def, smoothnessDefect_def]
  set p : U := a (IsLocalRing.closedPoint R') with hp
  change _ = (letI : Algebra R (X.presheaf.stalk (g p)) := stalkAlgebra f (g p)
    letI : Algebra (X.presheaf.stalk (g p)) R' := pointAlgebra (a ≫ g)
    Module.length R' (Submodule.torsion R' (R' ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R])))
  letI iRO : Algebra R (X.presheaf.stalk (g p)) := stalkAlgebra f (g p)
  letI iOR' : Algebra (X.presheaf.stalk (g p)) R' := pointAlgebra (a ≫ g)
  letI iRO' : Algebra R (U.presheaf.stalk p) := stalkAlgebra (g ≫ f) p
  letI iO'R' : Algebra (U.presheaf.stalk p) R' := pointAlgebra a
  letI iOO' : Algebra (X.presheaf.stalk (g p)) (U.presheaf.stalk p) := (g.stalkMap p).hom.toAlgebra
  haveI : IsScalarTower R (X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro r
      change stalkAlgebraMap (g ≫ f) p r = (g.stalkMap p).hom (stalkAlgebraMap f (g p) r)
      rw [stalkAlgebraMap_apply, stalkAlgebraMap_apply, Scheme.Hom.germ_stalkMap_apply g ⊤ p trivial]
      rfl)
  haveI : IsScalarTower (X.presheaf.stalk (g p)) (U.presheaf.stalk p) R' :=
    IsScalarTower.of_algebraMap_eq' (by
      change (Scheme.stalkClosedPointTo (a ≫ g)).hom = (Scheme.stalkClosedPointTo a).hom.comp (g.stalkMap p).hom
      rw [Scheme.stalkClosedPointTo_comp]
      rfl)
  haveI : IsLocalization.Away (1 : X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (g.stalkMap p))
  haveI : Algebra.FormallyEtale (X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : X.presheaf.stalk (g p)))
  let e₁ : (U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R] ≃ₗ[U.presheaf.stalk p]
      Ω[U.presheaf.stalk p⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (X.presheaf.stalk (g p)) (U.presheaf.stalk p)
  let e₂ : R' ⊗[U.presheaf.stalk p] Ω[U.presheaf.stalk p⁄R] ≃ₗ[R']
      R' ⊗[U.presheaf.stalk p] ((U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R]) :=
    (e₁.symm.baseChange (U.presheaf.stalk p) R' _ _)
  let e₃ : R' ⊗[U.presheaf.stalk p] ((U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R])
      ≃ₗ[R'] R' ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange (X.presheaf.stalk (g p)) (U.presheaf.stalk p) R' R'
      Ω[X.presheaf.stalk (g p)⁄R]
  exact length_torsion_eq_of_equiv (e₂.trans e₃)

end Invariance

theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (hUV : U ≤ V)
    [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  let W : (V : Scheme.{u}).Opens := V.ι ⁻¹ᵁ U
  have hW : V.ι ''ᵁ W = U := by
    apply le_antisymm
    · exact (Scheme.Hom.image_preimage_le _ _)
    · intro y hy
      exact ⟨⟨y, hUV hy⟩, hy, rfl⟩
  have h1 : IsIso (f ∣_ V ∣_ W) := inferInstance
  have h2 : IsIso (f ∣_ (V.ι ''ᵁ W)) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrict f V W)).mp h1
  rwa [hW] at h2

theorem exists_lift_of_apply_closedPoint_mem {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g]
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (a : Spec (CommRingCat.of R') ⟶ X)
    (h : a (IsLocalRing.closedPoint R') ∈ Set.range g) :
    ∃ a' : Spec (CommRingCat.of R') ⟶ U, a' ≫ g = a := by
  have hrange : Set.range a ⊆ Set.range g := by
    rintro _ ⟨z, rfl⟩
    have hz : a z ⤳ a (IsLocalRing.closedPoint R') :=
      (IsLocalRing.specializes_closedPoint z).map a.continuous
    exact g.isOpenEmbedding.isOpen_range.stableUnderGeneralization hz h
  exact ⟨IsOpenImmersion.lift g a hrange, IsOpenImmersion.lift_fac _ _ _⟩

section Chart

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : X.Opens) (hU : IsAffineOpen U)

abbrev chartAlgebra : Algebra R Γ(X, U) :=
  ((X.presheaf.map (homOfLE le_top).op).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra

theorem fromSpec_comp_eq :
    hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (@algebraMap R Γ(X, U) _ _ (chartAlgebra f U))) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hU
    (V := U) (U := ⊤) le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  rw [← h]
  congr 1

include hU in

theorem finiteType_chartAlgebra [LocallyOfFiniteType f] :
    @Algebra.FiniteType R Γ(X, U) _ _ (chartAlgebra f U) := by
  have h := f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of R))) hU (le_top : U ≤ f ⁻¹ᵁ ⊤)
  have h' := h.comp (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)
  exact h'

end Chart

section GenericPoint

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]

theorem apply_bot_mem_smoothLocus (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K)))
    {R' : Type u} [CommRing R'] [IsDomain R'] [Algebra R R'] (hinj : Function.Injective (algebraMap R R'))
    (a : Spec (CommRingCat.of R') ⟶ X) (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    a (⊥ : PrimeSpectrum R') ∈ f.smoothLocus := by
  haveI := hK
  have h1 : f (a (⊥ : PrimeSpectrum R')) = (⊥ : PrimeSpectrum R) := by
    rw [← Scheme.Hom.comp_apply, ha]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R R') ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ hinj
  have h2 : (specGenericFibreInclusion R K) (⊥ : PrimeSpectrum K) = (⊥ : PrimeSpectrum R) := by
    rw [specGenericFibreInclusion_eq]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R K) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := specGenericFibreInclusion R K) (a (⊥ : PrimeSpectrum R')) (⊥ : PrimeSpectrum K) (by rw [h1, h2])
  haveI : Flat (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq, HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom]
    have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    exact RingHom.flat_algebraMap_iff.mpr this
  have hle := AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_isPullback
    (IsPullback.of_hasPullback f (specGenericFibreInclusion R K))
  have hz' : z ∈ (pullback.snd f (specGenericFibreInclusion R K)).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  have := hle hz'
  rwa [Scheme.Hom.mem_preimage, hz] at this

end GenericPoint

section SmoothLocusChart

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  [LocallyOfFinitePresentation f] (U : X.Opens) (hU : IsAffineOpen U)

theorem mem_smoothLocus_iff_mem_algebra_smoothLocus (x : X) (hx : x ∈ U) :
    x ∈ f.smoothLocus ↔
      (letI : Algebra R Γ(X, U) := chartAlgebra f U
       hU.primeIdealOf ⟨x, hx⟩ ∈ Algebra.smoothLocus R Γ(X, U)) := by
  letI iR : Algebra R Γ(X, U) := chartAlgebra f U
  letI iΓ : Algebra Γ(Spec (CommRingCat.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
  letI iRΓ : Algebra R Γ(Spec (CommRingCat.of R), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toAlgebra
  haveI : IsScalarTower R Γ(Spec (CommRingCat.of R), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' rfl
  rw [Scheme.Hom.mem_smoothLocus,
    AlgebraicGeometry.formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) U hU le_top hx]
  change Algebra.IsSmoothAt Γ(Spec (CommRingCat.of R), ⊤) (hU.primeIdealOf ⟨x, hx⟩).asIdeal ↔
    Algebra.IsSmoothAt R (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  haveI : IsLocalization.Away (1 : R) Γ(Spec (CommRingCat.of R), ⊤) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv)
  haveI : Algebra.FormallyEtale R Γ(Spec (CommRingCat.of R), ⊤) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : R))
  exact (Algebra.FormallySmooth.iff_restrictScalars (R := R) (A := Γ(Spec (CommRingCat.of R), ⊤))).symm

end SmoothLocusChart

theorem primeIdealOf_fromSpec_apply {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (z : PrimeSpectrum Γ(X, U)) (h : hU.fromSpec z ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec z, h⟩ = z := by
  apply hU.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]

end NeronSmootheningDrop

end

