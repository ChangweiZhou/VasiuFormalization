import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.ExtensiblePairExtension
import RequestProject.Conditional.SourceFaithfulFiniteLevelTransfer

/-!
# Source-faithful full-level Target-M specification

Va3 3.2.3(1)--(3),(6) puts the extension property on the full prime-to-p
model, and smooth finite-type geometry on its finite quotients. This public
interface retains the actual inverse-limit presentation and an independently
specified FULL generic object. It never identifies the full generic fibre
with a chosen finite-level Shimura variety.

The theorem below is conditional on construction of the displayed geometric
input. In particular, FullPrimeToPICM.levelwiseExtension remains the actual
healthy-regular extension obligation; no theorem here constructs it for the
modular family. The separate exact finite-generic comparison and transfer
interfaces are in SourceFaithfulFiniteLevelTransfer.

The former weakening of the legacy TargetMSpine is preserved in
docs/archive/TargetMSourceFaithful_legacy_20261009.lean.txt. It is not
imported by this corrected path.
Neither arbitrary pro-etale descent of EP (Va3 Remark 3.2.3.1(6)) nor
Mathlib Smooth of the full model is an input. These interface corrections
are not a proof of a fatal flaw in Vasiu's main theorem.
-/

noncomputable section
namespace VasiuICM
open CategoryTheory AlgebraicGeometry
open ICMGeometry FiniteLevel

/-- Source geometry for the corrected conditional endpoint. The full generic
scheme V and its K-structure are parameters, independently of the integral
model and independently of every finite generic quotient. -/
structure TargetMSourceFaithfulInput (Γ : Type) [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (O : Type) [CommRing O]
    (T : HealthyRegularTestClass O) (V : Scheme.{0}) (v : V ⟶ genericBase O) where
  fullTower : FullHeckeICM.FullPrimeToPICM Γ O T
  genericIso : genericFibre fullTower.modelStructure ≅ V
  genericIso_over : genericIso.hom ≫ v = genericFibreStruct fullTower.modelStructure
  genericAction : Γ →* AutOver v
  genericIso_equivariant : ∀ γ : Γ,
    genericFibreMap (fullTower.action γ).toHom
        (AutOver.toHom_over (fullTower.action γ)) ≫ genericIso.hom =
      genericIso.hom ≫ (genericAction γ).toHom
  levelPresentation : ∀ {H : CompactOpenSubgroup Γ},
    H.toSubgroup ≤ fullTower.baseLevel.toSubgroup →
      ProEtale.FiniteTransitionProEtaleCoverData (fullTower.levels H).proj

namespace TargetMSourceFaithfulInput
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  {V : Scheme.{0}} {v : V ⟶ genericBase O}
  (I : TargetMSourceFaithfulInput Γ O T V v)

/-- The full source conclusion is constructed from the actual tower, exact
full generic comparison and retained finite-transition presentations. -/
def fullConclusion : FullPrimeToPSourceConclusion Γ T :=
  FullPrimeToPSourceConclusion.ofFullPrimeToPICM I.fullTower V v I.genericIso
    I.genericIso_over I.genericAction I.genericIso_equivariant I.levelPresentation

@[simp] theorem fullConclusion_model : I.fullConclusion.model = I.fullTower.model := rfl
@[simp] theorem fullConclusion_generic : I.fullConclusion.generic = V := rfl

end TargetMSourceFaithfulInput

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  {V : Scheme.{0}} {v : V ⟶ genericBase O}

/-- Corrected conditional full-level conclusion. EP belongs to the full
model. Each sufficiently small finite quotient is smooth of finite type and
has an actual all-level EP cover; no finite quotient is asserted to have EP. -/
def TargetMConclusionSourceFaithful (I : TargetMSourceFaithfulInput Γ O T V v) : Prop :=
  IsFullPrimeToPCanonicalModel T I.fullTower.modelStructure v I.genericIso ∧
  (∀ ⦃Z : Scheme.{0}⦄ (g : ∀ H : CompactOpenSubgroup Γ, Z ⟶ (I.fullTower.levels H).Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      g H₁ ≫ I.fullTower.levels.transition h = g H₂) →
    ∃! f : Z ⟶ I.fullTower.model, ∀ H, f ≫ (I.fullTower.levels H).proj = g H) ∧
  ∀ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ I.fullTower.baseLevel.toSubgroup →
    Smooth (I.fullTower.levels H).structMor ∧
    LocallyOfFiniteType (I.fullTower.levels H).structMor ∧
    QuasiCompact (I.fullTower.levels H).structMor ∧
    Surjective (I.fullTower.levels H).structMor ∧
    Nonempty (AllLevelCoverWithEP T (I.fullTower.levels H).structMor)

/-- Assemble the correctly typed conclusion without the legacy TargetMSpine
or compact-quotient EP descent. This proves a conditional interface theorem,
not the existence of the required actual Shimura input. -/
theorem targetMSpine_sourceFaithful (I : TargetMSourceFaithfulInput Γ O T V v) :
    TargetMConclusionSourceFaithful I := by
  refine ⟨I.fullTower.isFullPrimeToPCanonicalModel v I.genericIso I.genericIso_over,
    I.fullTower.isLimitOfLevels, ?_⟩
  intro H hH
  exact ⟨I.fullTower.quotient_smooth hH,
    I.fullTower.isSmoothTower.locallyOfFiniteType hH,
    I.fullTower.isSmoothTower.quasiCompact hH,
    I.fullTower.quotient_surjective H,
    ⟨I.fullConclusion.allLevelCover hH⟩⟩

/-- The finite-level extension consequence is only for extensible pairs,
and still requires the source's purity/healthy-cover descent theorem. -/
theorem targetM_finite_extensiblePairExtension
    (I : TargetMSourceFaithfulInput Γ O T V v)
    (descent : Va3ExtensiblePairDescent T) {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ I.fullTower.baseLevel.toSubgroup) :
    HasExtensiblePairExtensionProperty T (I.fullTower.levels H).structMor := by
  letI : Smooth (I.fullConclusion.levels H).structMor :=
    I.fullConclusion.smooth_quotient hH
  exact (I.fullConclusion.allLevelCover hH).hasExtensiblePairExtensionProperty descent

/-- The corrected final consumer keeps the finite comparison on the finite
quotient while retaining the full-model conclusion. All missing geometric
comparison assumptions remain explicit; no legacy transfer is invoked. -/
theorem targetMSpine_sourceFaithful_of_transfer
    (I : TargetMSourceFaithfulInput Γ O T V v)
    {H : CompactOpenSubgroup Γ} {Vfin Y : Scheme.{0}}
    {finiteGenericStruct : Vfin ⟶ genericBase O}
    {genericProjection : I.fullConclusion.generic ⟶ Vfin}
    {ambientStruct : Y ⟶ baseScheme O} {genericToAmbient : Vfin ⟶ Y}
    (D : SourceFaithfulFiniteLevelTransferData I.fullConclusion H
      finiteGenericStruct genericProjection ambientStruct genericToAmbient)
    (hopen : IsOpenImmersion D.toAmbient) (hclosed : IsClosedImmersion D.toAmbient) :
    TargetMConclusionSourceFaithful I ∧
      IsSmoothIntegralModel (I.fullConclusion.levels H).structMor
        finiteGenericStruct D.finiteGenericIso ∧
      IsOpenImmersion D.toAmbient ∧ IsClosedImmersion D.toAmbient ∧
      HasAllLevelCoverWithEP T (I.fullConclusion.levels H).structMor :=
  ⟨targetMSpine_sourceFaithful I, D.finite_isSmoothIntegralModel,
    hopen, hclosed, D.finite_hasAllLevelCoverWithEP⟩

end VasiuICM
