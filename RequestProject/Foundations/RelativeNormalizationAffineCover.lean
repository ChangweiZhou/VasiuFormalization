import RequestProject.Conditional.SchemeNormalization
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Relative normalization from integral closedness on an affine cover

This is the local-to-global bridge for the all-level component. The chart
rings may have zero divisors. The input is ordinary relative integral
closedness on actual affine opens, not a scheme-normality conclusion field.
-/

open AlgebraicGeometry CategoryTheory

namespace VasiuICM.SchemeNormalization

universe u v

/-- Relative integral closedness on an affine covering family makes the
actual relative-normalization morphism an isomorphism. -/
theorem fromNormalization_isIso_of_isIntegrallyClosedIn_affineCover
    {X Y : Scheme.{u}} (j : X ⟶ Y) [QuasiCompact j] [QuasiSeparated j]
    {ι : Type v} (U : ι → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : iSup U = ⊤)
    (hclosed : ∀ i,
      letI := (j.app (U i)).hom.toAlgebra
      IsIntegrallyClosedIn Γ(Y, U i) Γ(X, j ⁻¹ᵁ U i)) :
    IsIso j.fromNormalization := by
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme.{u})
    (f := j.fromNormalization) U hcover).mpr
  intro i
  change IsIso (j.fromNormalization ∣_ U i)
  apply (isIso_morphismRestrict_iff_isIso_app j.fromNormalization (hU i)).mpr
  let A : Type u := Γ(Y, U i)
  let B : Type u := Γ(X, j ⁻¹ᵁ U i)
  letI : Algebra A B := (j.app (U i)).hom.toAlgebra
  letI : IsIntegrallyClosedIn A B := hclosed i
  have hbij : Function.Bijective (algebraMap A (integralClosure A B)) := by
    constructor
    · intro a b hab
      apply IsIntegralClosure.algebraMap_injective A A B
      exact congrArg (fun z : integralClosure A B => (z : B)) hab
    · intro z
      obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral z.property
      exact ⟨a, Subtype.ext ha⟩
  letI : IsIso (CommRingCat.ofHom
      (algebraMap A (integralClosure A B))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  rw [j.fromNormalization_app (hU i)]
  infer_instance

/-- Conversely, identity relative normalization gives relative integral
closedness on every actual affine chart. This extracts the ring-level input
from the checked smooth finite-stage normalization theorem. -/
theorem isIntegrallyClosedIn_of_isNormalizationOfIn_id
    {X Y : Scheme.{u}} (j : X ⟶ Y) [QuasiCompact j] [QuasiSeparated j]
    (h : IsNormalizationOfIn j (𝟙 Y))
    {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := (j.app U).hom.toAlgebra
    IsIntegrallyClosedIn Γ(Y, U) Γ(X, j ⁻¹ᵁ U) := by
  obtain ⟨e, he⟩ := h
  have hfrom : j.fromNormalization = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [he]
    simp
  letI : IsIso j.fromNormalization := hfrom ▸ inferInstance
  let A : Type u := Γ(Y, U)
  let B : Type u := Γ(X, j ⁻¹ᵁ U)
  letI : Algebra A B := (j.app U).hom.toAlgebra
  haveI : IsIso (j.fromNormalization.app U) :=
    (isIso_morphismRestrict_iff_isIso_app j.fromNormalization hU).mp inferInstance
  haveI : IsIso (CommRingCat.ofHom (algebraMap A (integralClosure A B))) :=
    IsIso.of_isIso_fac_right (j.fromNormalization_app hU).symm
  have hbij : Function.Bijective (algebraMap A (integralClosure A B)) :=
    (ConcreteCategory.isIso_iff_bijective
      (CommRingCat.ofHom (algebraMap A (integralClosure A B)))).mp inferInstance
  apply isIntegrallyClosedIn_iff.mpr
  constructor
  · intro a b hab
    apply hbij.1
    exact Subtype.ext hab
  · intro x hx
    obtain ⟨a, ha⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨a, congrArg (fun z : integralClosure A B => (z : B)) ha⟩

/-- The identity is the relative normalization if the actual affine chart
rings are relatively integrally closed in the source chart rings. -/
theorem isNormalizationOfIn_id_of_isIntegrallyClosedIn_affineCover
    {X Y : Scheme.{u}} (j : X ⟶ Y) [QuasiCompact j] [QuasiSeparated j]
    {ι : Type v} (U : ι → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : iSup U = ⊤)
    (hclosed : ∀ i,
      letI := (j.app (U i)).hom.toAlgebra
      IsIntegrallyClosedIn Γ(Y, U i) Γ(X, j ⁻¹ᵁ U i)) :
    IsNormalizationOfIn j (𝟙 Y) := by
  letI : IsIso j.fromNormalization :=
    fromNormalization_isIso_of_isIntegrallyClosedIn_affineCover j U hU hcover hclosed
  exact ⟨(asIso j.fromNormalization).symm, by simp⟩

end VasiuICM.SchemeNormalization

#print axioms VasiuICM.SchemeNormalization.fromNormalization_isIso_of_isIntegrallyClosedIn_affineCover
#print axioms VasiuICM.SchemeNormalization.isIntegrallyClosedIn_of_isNormalizationOfIn_id
#print axioms VasiuICM.SchemeNormalization.isNormalizationOfIn_id_of_isIntegrallyClosedIn_affineCover
