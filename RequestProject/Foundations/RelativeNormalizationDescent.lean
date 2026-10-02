import RequestProject.Conditional.SchemeNormalization
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Descent of identity relative normalization

This is the descent step from the source component to the actual Galois
quotient. Smoothness belongs to the finite étale covering map, not to the
all-level component being normalized.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.SchemeNormalization

universe u

/-- Identity relative normalization descends along a smooth fpqc cover.
Smoothness is used only for normalization's base-change theorem. -/
theorem isNormalizationOfIn_id_of_smooth_surjective_baseChange
    {X Y T : Scheme.{u}} (j : X ⟶ Y)
    [QuasiCompact j] [QuasiSeparated j]
    (p : T ⟶ Y) [Smooth p] [Surjective p] [QuasiCompact p]
    (h : IsNormalizationOfIn (pullback.snd j p) (𝟙 T)) :
    IsNormalizationOfIn j (𝟙 Y) := by
  obtain ⟨e, he⟩ := h
  have hfrom : (pullback.snd j p).fromNormalization = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [he]
    simp
  letI : IsIso (pullback.snd j p).fromNormalization :=
    hfrom ▸ inferInstance
  letI : IsIso (pullback.snd j.fromNormalization p) :=
    IsIso.of_isIso_fac_left (j.normalizationPullback_snd p)
  letI : IsIso j.fromNormalization :=
    MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := j.fromNormalization) (g := p)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (inferInstance : IsIso (pullback.snd j.fromNormalization p))
  exact ⟨(asIso j.fromNormalization).symm, by simp⟩

end VasiuICM.SchemeNormalization

#print axioms VasiuICM.SchemeNormalization.isNormalizationOfIn_id_of_smooth_surjective_baseChange
