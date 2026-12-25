import StacksFrontier.AlgebraicGeometry.Descent.FpqcAffine
import StacksFrontier.AlgebraicGeometry.Descent.AffineFpqcFamilyEffective
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.Fppf
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.RingTheory.Smooth.RegularRing
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import RequestProject.Crystalline.FinitePresentationFppfLocalOnSource
import RequestProject.Conditional.Va3NormalFlatClopenExtensionFromInputs

/-! # Bridge to the Stacks Project formalization

This is the only file of `RequestProject` that imports `Stacks` (AxiomMath/Stacks at
`0fda22615cc667db43a1f335ab21abba659c976e`, built on the same Mathlib). It imports single files,
never a whole library or folder, so the rest of the project depends on as little of Stacks as
possible. Results that this project carried as named hypotheses, and that Stacks proves, are
proved here from the Stacks statements; consumers can switch to them one at a time.

## Main results

* `VasiuICM.StacksBridge.isAffineHom_descendsAlong_fpqc`: affineness descends along fpqc covers
  (Stacks 02L5).
* `VasiuICM.StacksBridge.descentData_isFamilyEffective_of_isAffineHom`: an fpqc descent datum
  whose structure morphisms are affine is effective, over an arbitrary base scheme (Stacks 0245).
  This is the general statement that `MATHLIB_GAPS.md` listed as absent; the local
  `Crystalline/AffineEffectiveDescent.lean` proves only the affine-base case.
* `VasiuICM.StacksBridge.locallyOfFinitePresentationIsFppfLocalOnSource`: the project's named
  hypothesis `Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource`
  (Stacks 02VM), proved from Stacks 036N. Locally it was reduced to the algebraic statement
  `FinitePresentationFaithfullyFlatTowerDescent`, which is no longer needed.
* `VasiuICM.StacksBridge.contractedProductQuotient_inputs`: the auxiliary fppf inputs of the
  contracted product with no general hypothesis left (flatness from the project's own
  `flatIsFppfLocalOnSource`, local finite presentation from Stacks).
* `VasiuICM.StacksBridge.isDomain_stalk_of_smooth_over_dvr`: a scheme smooth over a discrete
  valuation ring has domain stalks (Stacks 056S, smooth over regular is regular, with the
  regular-local-ring theory of Stacks), the hypothesis `hStalk` of
  `VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass`, which
  `MATHLIB_GAPS.md` listed as absent ("regular ⇒ normal ⇒ domain stalks").
* `VasiuICM.StacksBridge.isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr`: such a scheme is
  normal (Stacks 0567), used for `ModularLevelwiseExtension` on smooth test schemes.
* `VasiuICM.StacksBridge.normalFlatGenericClopenExtension_smoothTestClass_of_dense`: that theorem
  with `hStalk` discharged; only the generic-fibre density hypothesis remains.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.StacksBridge

/-- **Stacks 02L5.** Being an affine morphism descends along fpqc coverings (surjective, flat,
quasi-compact morphisms). -/
theorem isAffineHom_descendsAlong_fpqc :
    MorphismProperty.DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  Stacks.Descent.isAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact

/-- **Stacks 0245.** A descent datum relative to an fpqc covering family of an arbitrary scheme,
all of whose structure morphisms are affine, is effective. -/
theorem descentData_isFamilyEffective_of_isAffineHom {S : Scheme.{u}} {I : Type u}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S) (D : DescentData f)
    (hD : ∀ i, IsAffineHom (D.obj i).hom) :
    D.IsFamilyEffective :=
  DescentData.isFamilyEffective_of_isAffineHom f hf D hD

/-- **Local finite presentation is fppf local on the source** (the project's hypothesis
`Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource`), from Stacks 036N,
applied to the one-member fppf covering `{c}`. -/
theorem locallyOfFinitePresentationIsFppfLocalOnSource :
    Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource.{u} := by
  intro P Q T c g hflat hsurj hlfp hcg
  exact MorphismProperty.IsLocalAtSource.of_forall_comp
    (P := @LocallyOfFinitePresentation.{u}) (K := Scheme.fppfPrecoverage)
    (Scheme.Hom.singleton_mem_fppfPrecoverage c) (fun _ _ hg => by cases hg; exact hcg)

open Va3.Dieudonne.Messing in
/-- **The auxiliary fppf inputs of the contracted product, unconditionally**: for an arbitrary
contracted-product quotient `D`, local finite presentation of the quotient morphism and flatness
and local finite presentation of `V → S` give `ContractedProductQuotient.Inputs`. -/
theorem contractedProductQuotient_inputs {S : Scheme.{u}} {A : CommGroupSchemeOver S}
    {K V : LocallyFreeVectorGroup S} {X : VectorExtensionByGroup A K}
    {φ : LocallyFreeVectorGroupHom K V} (D : ContractedProductQuotient X φ)
    (hq : LocallyOfFinitePresentation D.q.left) (hVflat : Flat V.toGroup.hom)
    (hVlfp : LocallyOfFinitePresentation V.toGroup.hom) : D.Inputs :=
  .of_fppfLocalOnSource D hq hVflat hVlfp flatIsFppfLocalOnSource
    locallyOfFinitePresentationIsFppfLocalOnSource

/-- **Stacks 056S** in the form used below: a scheme smooth over the spectrum of a regular ring
is regular. This is the proof of Stacks' `isRegular_of_smooth_over_regular` (in
`StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization`), repeated
here so that the bridge does not import the Chow library, whose import closure exceeds the
default Linux limit on memory mappings. -/
private theorem isRegular_of_smooth_over_regularRing {R : Type u} [CommRing R] [IsRegularRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f] : IsRegular X := by
  intro x
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.val := by
    rw [← TopologicalSpace.Opens.mem_iSup, iSup_affineOpens_eq_top]
    trivial
  refine ⟨U, hxU, ?_⟩
  let : IsRegularRing Γ(Spec (.of R), ⊤) :=
    IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  let φ := (f.appLE ⊤ U.val (le_top : U.val ≤ f ⁻¹ᵁ ⊤)).hom
  let : Algebra Γ(Spec (.of R), ⊤) Γ(X, U.val) := φ.toAlgebra
  let : Algebra.Smooth Γ(Spec (.of R), ⊤) Γ(X, U.val) :=
    (f.smooth_appLE (isAffineOpen_top _) U.property le_top).toAlgebra
  exact Algebra.isRegularRing_of_smooth Γ(Spec (.of R), ⊤) Γ(X, U.val)

/-- **Smooth over a discrete valuation ring ⇒ domain stalks.** The base is regular (a DVR is a
Dedekind domain), a scheme smooth over a regular base is regular (Stacks 056S), its stalks are
regular local rings, and regular local rings are domains. -/
theorem isDomain_stalk_of_smooth_over_dvr (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {Y : Scheme.{0}} (fY : Y ⟶ ICMGeometry.baseScheme O)
    (hfY : Smooth fY) (y : Y) : IsDomain (Y.presheaf.stalk y) := by
  let fY' : Y ⟶ Spec (CommRingCat.of O) := fY
  have : Smooth fY' := hfY
  have hreg : IsRegular Y := isRegular_of_smooth_over_regularRing (R := O) fY'
  have := hreg.isRegularLocalRing_stalk y
  exact IsRegularLocalRing.isDomain _

/-- **Smooth over a discrete valuation ring ⇒ normal**: every local ring is an integrally closed
domain. As in `isDomain_stalk_of_smooth_over_dvr` the stalks are regular local rings (Stacks 056S);
these are integrally closed (Stacks 0567). -/
theorem isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Y : Scheme.{0}} (fY : Y ⟶ ICMGeometry.baseScheme O)
    (hfY : Smooth fY) (y : Y) :
    IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y) := by
  let fY' : Y ⟶ Spec (CommRingCat.of O) := fY
  have : Smooth fY' := hfY
  have hreg : IsRegular Y := isRegular_of_smooth_over_regularRing (R := O) fY'
  have := hreg.isRegularLocalRing_stalk y
  exact ⟨IsRegularLocalRing.isDomain _, isIntegrallyClosed_of_isRegularLocalRing _⟩

/-- `VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass` with its stalk
hypothesis proved from Stacks; the density of the generic fibre is the one input left. -/
theorem normalFlatGenericClopenExtension_smoothTestClass_of_dense (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O]
    (hDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ ICMGeometry.baseScheme O), Smooth fY →
      DenseRange (ICMGeometry.genericFibreProj fY).base) :
    ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass O) :=
  ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass O
    (fun fY hfY y => isDomain_stalk_of_smooth_over_dvr O fY hfY y) hDense

end VasiuICM.StacksBridge
#print axioms VasiuICM.StacksBridge.isAffineHom_descendsAlong_fpqc
#print axioms VasiuICM.StacksBridge.descentData_isFamilyEffective_of_isAffineHom
#print axioms VasiuICM.StacksBridge.locallyOfFinitePresentationIsFppfLocalOnSource
#print axioms VasiuICM.StacksBridge.contractedProductQuotient_inputs
#print axioms VasiuICM.StacksBridge.isDomain_stalk_of_smooth_over_dvr
#print axioms VasiuICM.StacksBridge.normalFlatGenericClopenExtension_smoothTestClass_of_dense
#print axioms VasiuICM.StacksBridge.isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr
