import RequestProject.Foundations.GenericFibreNormalization
import Mathlib.AlgebraicGeometry.Limits

/-!
# Relative normalization on an open cover and on a coproduct

Identity relative normalization is local on the target. This follows by
checking that the actual normalization morphism is an isomorphism on an
open cover, using compatibility of normalization with smooth base change
only for the open immersions of that cover.

The generic-fibre specialization assembles relative normalization on the
actual scheme coproduct from relative normalization on its summands. It
does not assume smoothness, finite presentation, or local Noetherianity of
any summand or of the coproduct.

Source draft; no focused Lean check has been run on this file.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace VasiuICM.SchemeNormalization

universe u

/-- If the actual pullbacks of a qcqs morphism to an open cover have identity
relative normalization, then the original morphism does as well. -/
theorem isNormalizationOfIn_id_of_openCover
    {X Y : Scheme.{u}} (j : X ⟶ Y)
    [QuasiCompact j] [QuasiSeparated j]
    (𝒰 : Y.OpenCover)
    (h : ∀ i, IsNormalizationOfIn
      (pullback.snd j (𝒰.f i)) (𝟙 (𝒰.X i))) :
    IsNormalizationOfIn j (𝟙 Y) := by
  haveI : IsIso j.fromNormalization := by
    apply (IsZariskiLocalAtTarget.iff_of_openCover
      (P := MorphismProperty.isomorphisms Scheme.{u}) 𝒰).mpr
    intro i
    change IsIso (pullback.snd j.fromNormalization (𝒰.f i))
    obtain ⟨e, he⟩ := h i
    have hfrom : (pullback.snd j (𝒰.f i)).fromNormalization = e.inv := by
      apply (cancel_epi e.hom).mp
      rw [he]
      simp
    letI : IsIso (pullback.snd j (𝒰.f i)).fromNormalization :=
      hfrom ▸ inferInstance
    exact IsIso.of_isIso_fac_left (j.normalizationPullback_snd (𝒰.f i))
  exact ⟨(asIso j.fromNormalization).symm, by simp⟩

end VasiuICM.SchemeNormalization

namespace VasiuICM.GenericFibreNormalization

attribute [local instance] genericInclusion_quasiCompact
  genericInclusion_quasiSeparated

/-- Relative normalization in the actual generic fibre assembles over an
arbitrary scheme coproduct. Only the summands' normalization properties are
used; their structure morphisms need not be smooth or locally of finite type. -/
theorem genericFibreProj_sigmaDesc_isNormalization_id
    {O : Type} [CommRing O] {ι : Type}
    (X : ι → Scheme.{0})
    (q : ∀ i, X i ⟶ ICMGeometry.baseScheme O)
    (h : ∀ i,
      letI : QuasiCompact (ICMGeometry.genericFibreProj (q i)) := by
        change QuasiCompact (pullback.fst (q i) (ICMGeometry.genericInclusion O))
        infer_instance
      letI : QuasiSeparated (ICMGeometry.genericFibreProj (q i)) := by
        change QuasiSeparated (pullback.fst (q i) (ICMGeometry.genericInclusion O))
        infer_instance
      SchemeNormalization.IsNormalizationOfIn
        (ICMGeometry.genericFibreProj (q i)) (𝟙 (X i))) :
    letI : QuasiCompact (ICMGeometry.genericFibreProj (Sigma.desc q)) := by
      change QuasiCompact (pullback.fst (Sigma.desc q) (ICMGeometry.genericInclusion O))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj (Sigma.desc q)) := by
      change QuasiSeparated (pullback.fst (Sigma.desc q) (ICMGeometry.genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj (Sigma.desc q)) (𝟙 (∐ X)) := by
  let r := Sigma.desc q
  let j := ICMGeometry.genericFibreProj r
  haveI : QuasiCompact j := by
    dsimp [j, ICMGeometry.genericFibreProj]
    infer_instance
  haveI : QuasiSeparated j := by
    dsimp [j, ICMGeometry.genericFibreProj]
    infer_instance
  apply SchemeNormalization.isNormalizationOfIn_id_of_openCover j (sigmaOpenCover X)
  intro i
  change SchemeNormalization.IsNormalizationOfIn
    (pullback.snd j (Sigma.ι X i)) (𝟙 (X i))
  let jᵢ := ICMGeometry.genericFibreProj (q i)
  haveI : QuasiCompact jᵢ := by
    dsimp [jᵢ, ICMGeometry.genericFibreProj]
    infer_instance
  haveI : QuasiSeparated jᵢ := by
    dsimp [jᵢ, ICMGeometry.genericFibreProj]
    infer_instance
  have hi : Sigma.ι X i ≫ r = q i := by simp [r]
  have hpb := isPullback_genericFibreMap (Sigma.ι X i) hi
  have hcomp : hpb.isoPullback.inv ≫ jᵢ = pullback.snd j (Sigma.ι X i) :=
    hpb.isoPullback_inv_snd
  have hnormalized := SchemeNormalization.IsNormalizationOfIn.generic_precompose_iso
    jᵢ (h i) hpb.isoPullback.symm
  convert hnormalized using 1
  exact hcomp.symm

end VasiuICM.GenericFibreNormalization

#print axioms VasiuICM.SchemeNormalization.isNormalizationOfIn_id_of_openCover
#print axioms VasiuICM.GenericFibreNormalization.genericFibreProj_sigmaDesc_isNormalization_id
