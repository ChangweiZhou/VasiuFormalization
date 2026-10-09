/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New canonical comparison between the original translation differential
and the relative differential of the actual translation endomorphism.
Uses the accepted producers selected from anthropics/fermats-last-theorem
at 6e837e75355538c7f80bab5b956861e86c4eacc2.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicRelativeTranslationCocycle

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u
noncomputable section

namespace GoodReductionJacobian.RelativeGroupLaw

open Scheme.Hom AnthropicKaehlerComposition AnthropicKaehlerComparison

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)
  (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)

/-- The chartwise translation ratio Ψ_a and the relative translation
differential δ_a are related by the actual ordinary base-change map θ_q.
This is the bridge needed to transport the proved endomorphism cocycle to
the original chartwise comparisons. Its equality transports and pullback
associator are the canonical Mathlib ones. -/
theorem translationEndomorphism_differentialComparison
    [SmoothOfRelativeDimension 1 g] :
    (Scheme.Modules.pullbackComp (LG.translationEndomorphism a)
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).hom.app
        g.kaehler ≫
      (Scheme.Modules.pullbackCongr (LG.translationEndomorphism_fst a)).hom.app
        g.kaehler ≫
      (LG.translationDifferentialIso a).hom ≫
      kaehlerPullbackMap g
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (IsPullback.of_hasPullback g
          (Spec.map (CommRingCat.ofHom (algebraMap R B)))).w =
    (Scheme.Modules.pullback (LG.translationEndomorphism a)).map
        (kaehlerPullbackMap g
          (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
          (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
          (IsPullback.of_hasPullback g
            (Spec.map (CommRingCat.ofHom (algebraMap R B)))).w) ≫
      kaehlerPullbackMap
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (LG.translationEndomorphism a) (LG.translationEndomorphism_square a) := by
  let p := pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  let q := pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  rw [LG.translationDifferentialIso_hom_comp]
  rw [kaehlerPullbackMap_congr g p (LG.translationEndomorphism_fst a)
    (comp_square g p p q (LG.translationEndomorphism a)
      pullback.condition (LG.translationEndomorphism_square a))]
  exact pullbackComp_hom_comp_kaehlerPullbackMap g p p q
    (LG.translationEndomorphism a) pullback.condition (LG.translationEndomorphism_square a)

end GoodReductionJacobian.RelativeGroupLaw

end
