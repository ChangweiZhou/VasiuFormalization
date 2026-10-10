import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.ExtensiblePairExtension
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# A finite-level transfer interface attached to the actual full model

Source: Va3, 3.2.3(1)-(3), 3.2.3.2(a), and the full-object/compact-quotient
distinction in Lemma 6.2.3.

The full object is `C.model`, with its independent full generic object,
prime-to-p action, inverse-limit identification and extension property. The
finite object is definitionally the actual quotient `(C.levels H).Q`. Smoothness
of finite type is derived only for this quotient. Its all-level EP cover uses
exactly `C.model` and exactly `(C.levels H).proj`.

`SourceFaithfulFiniteLevelTransferData` records what a concrete application
still has to identify: the finite quotient's generic fibre, compatibility with
the independently specified full-to-finite generic projection, and an actual
finite-quotient-to-ambient morphism with its generic comparison. It does not
identify the full generic fibre with the finite-level Shimura variety.

The open/closed comparison remains an explicit hypothesis of `transferGeometry`.
The finite-level extension theorem is conditional on `Va3ExtensiblePairDescent`
for the supplied test class, and concerns extensible pairs only. This file
does not construct those comparison or descent inputs, prove an identification
with a target normalization, or close Va3's main transfer theorem.

No legacy component carrier, finite-level EP descent `T`, compact-level ICM
witness `hcompact`, or Mathlib smoothness of the full object is an input. In
particular the legacy `Va3SourceIntegralComponent.sourceComponent_smooth`
does not enter this interface. The old finite-level and full-model finite-
presentation counterexamples remain unchanged.

The interface is checked separately from the legacy transfer development.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory
open VasiuICM.FiniteLevel

universe u

variable {O : Type u} [CommRing O]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {T : HealthyRegularTestClass O}

/-- The remaining finite generic and ambient comparisons at an actual compact
open quotient of a full prime-to-p model. The full generic object `C.generic`
and the finite generic object `V` are separate parameters. -/
structure SourceFaithfulFiniteLevelTransferData
    (C : FullPrimeToPSourceConclusion Γ T) (H : CompactOpenSubgroup Γ)
    {V : Scheme.{u}} (finiteGenericStruct : V ⟶ genericBase O)
    (genericProjection : C.generic ⟶ V)
    {Y : Scheme.{u}} (ambientStruct : Y ⟶ baseScheme O)
    (genericToAmbient : V ⟶ Y) where
  /-- The finite quotient lies in the smooth finite-type part of the tower. -/
  level_le : H.toSubgroup ≤ C.baseLevel.toSubgroup
  /-- The generic identification belongs to the finite quotient. -/
  finiteGenericIso : genericFibre (C.levels H).structMor ≅ V
  /-- It is an identification over the generic arithmetic base. -/
  finiteGenericIso_over :
    finiteGenericIso.hom ≫ finiteGenericStruct =
      genericFibreStruct (C.levels H).structMor
  /-- The specified generic projection agrees with the actual level projection.
  It is not silently defined to make the comparison hold. -/
  genericProjection_compat :
    C.genericIso.hom ≫ genericProjection =
      genericFibreMap (C.levels H).proj (C.levels H).proj_structMor ≫
        finiteGenericIso.hom
  /-- The integral comparison has the finite quotient as its source. -/
  toAmbient : (C.levels H).Q ⟶ Y
  /-- The integral comparison lies over the arithmetic base. -/
  toAmbient_over : toAmbient ≫ ambientStruct = (C.levels H).structMor
  /-- The generic comparison is the prescribed map into the ambient model. -/
  toAmbient_generic :
    finiteGenericIso.inv ≫ genericFibreProj (C.levels H).structMor ≫
      toAmbient = genericToAmbient

namespace SourceFaithfulFiniteLevelTransferData

variable {C : FullPrimeToPSourceConclusion Γ T} {H : CompactOpenSubgroup Γ}
  {V : Scheme.{u}} {finiteGenericStruct : V ⟶ genericBase O}
  {genericProjection : C.generic ⟶ V}
  {Y : Scheme.{u}} {ambientStruct : Y ⟶ baseScheme O}
  {genericToAmbient : V ⟶ Y}
  (D : SourceFaithfulFiniteLevelTransferData C H finiteGenericStruct
    genericProjection ambientStruct genericToAmbient)

include D

/-- Finite-level smooth geometry uses the quotient's own generic identification.
There is no extension-property field on the finite model. -/
theorem finite_isSmoothIntegralModel :
    IsSmoothIntegralModel (C.levels H).structMor finiteGenericStruct
      D.finiteGenericIso where
  smooth := C.smooth_quotient D.level_le
  surjective := C.surjective_quotient H
  genericIso_over := D.finiteGenericIso_over

/-- Finite type is attached only to the actual quotient. -/
theorem finite_finiteType :
    LocallyOfFiniteType (C.levels H).structMor ∧
      QuasiCompact (C.levels H).structMor :=
  ⟨C.locallyOfFiniteType_quotient D.level_le,
    C.quasiCompact_quotient D.level_le⟩

/-- The cover is the actual full model and its actual level projection,
retaining the finite-transition limit presentation from `C`. -/
def allLevelCover : AllLevelCoverWithEP T (C.levels H).structMor :=
  C.allLevelCover D.level_le

@[simp] theorem allLevelCover_carrier : D.allLevelCover.carrier = C.model := rfl

@[simp] theorem allLevelCover_proj :
    D.allLevelCover.proj = (C.levels H).proj := rfl

/-- The cover's structure morphism is the full model's structure morphism. -/
theorem allLevelCover_structureMorphism :
    D.allLevelCover.structureMorphism = C.structureMorphism :=
  (C.levels H).proj_structMor

/-- The exact quotient projection is pro-etale. -/
theorem projection_proEtale :
    ProEtale.IsVasiuProEtaleCover (C.levels H).proj :=
  D.allLevelCover.proj_proEtale

/-- The finite model is covered by the actual full model with EP. This is
weaker than, and does not assert, EP on the finite model. -/
theorem finite_hasAllLevelCoverWithEP :
    HasAllLevelCoverWithEP T (C.levels H).structMor :=
  ⟨D.allLevelCover⟩

/-- Va3 3.2.3.2(a), conditional on its descent theorem for `T`: only maps
already defined on an extensible open pair are required to extend at finite
level. Arbitrary generic-fibre maps into the finite quotient are not covered. -/
theorem finite_extensiblePairExtension (descent : Va3ExtensiblePairDescent T) :
    HasExtensiblePairExtensionProperty T (C.levels H).structMor := by
  letI : Smooth (C.levels H).structMor := C.smooth_quotient D.level_le
  exact AllLevelCoverWithEP.hasExtensiblePairExtensionProperty descent D.allLevelCover

/-- The source-faithful geometric output of an explicitly supplied finite
ambient comparison. This assembles geometry from the full tower and leaves
the open/closed comparison hypotheses visible. It is not a proof that a
canonical comparison or target-normalization identification exists. -/
theorem transferGeometry
    (hopen : IsOpenImmersion D.toAmbient)
    (hclosed : IsClosedImmersion D.toAmbient) :
    IsSmoothIntegralModel (C.levels H).structMor finiteGenericStruct
        D.finiteGenericIso ∧
      (LocallyOfFiniteType (C.levels H).structMor ∧
        QuasiCompact (C.levels H).structMor) ∧
      ProEtale.IsVasiuProEtaleCover (C.levels H).proj ∧
      HasExtensionProperty T C.structureMorphism ∧
      IsOpenImmersion D.toAmbient ∧ IsClosedImmersion D.toAmbient :=
  ⟨D.finite_isSmoothIntegralModel, D.finite_finiteType, D.projection_proEtale,
    C.extensionProperty, hopen, hclosed⟩

end SourceFaithfulFiniteLevelTransferData

end VasiuICM.ICMGeometry

#print axioms VasiuICM.ICMGeometry.SourceFaithfulFiniteLevelTransferData
#print axioms VasiuICM.ICMGeometry.SourceFaithfulFiniteLevelTransferData.transferGeometry
#print axioms VasiuICM.ICMGeometry.SourceFaithfulFiniteLevelTransferData.finite_extensiblePairExtension
