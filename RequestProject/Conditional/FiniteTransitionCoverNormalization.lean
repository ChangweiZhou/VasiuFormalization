import RequestProject.Conditional.FiniteTransitionProEtaleCover
import RequestProject.Foundations.RelativeNormalizationAffineTransitionLimit

/-!
# Relative normalization of retained finite-transition covers

An actual pro-étale presentation with finite transitions over a smooth
scheme over an integrally closed domain is relatively normal in its actual
generic fibre. The retained presentation supplies the actual affine, flat,
surjective transition maps. Its actual limit cone is transported to the
specified source using the retained isomorphism over the base.

No smoothness, affine, or normalization hypothesis on the limit is used.
The weak pro-étale-cover interfaces are unchanged. The final lemma also
preserves identity relative normalization under a smooth source morphism,
with the arithmetic base and its generic point fixed throughout.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace VasiuICM

namespace ProEtale.FiniteTransitionProEtaleCoverData

open GenericFibreNormalization

/-- The source of a retained finite-transition pro-étale presentation over a
smooth arithmetic model is its own relative normalization in its actual
generic fibre. This uses the retained actual cone and its specified
isomorphism over the base, not a choice of a weak pro-étale witness. -/
theorem genericFibreProj_isNormalization_id
    {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    {X M : Scheme.{0}} {f : X ⟶ M}
    (P : FiniteTransitionProEtaleCoverData f)
    (q : M ⟶ ICMGeometry.baseScheme O) (hq : Smooth q) :
    letI : QuasiCompact (ICMGeometry.genericFibreProj (f ≫ q)) := by
      letI := genericInclusion_quasiCompact O
      change QuasiCompact (pullback.fst (f ≫ q) (ICMGeometry.genericInclusion O))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj (f ≫ q)) := by
      letI := genericInclusion_quasiSeparated O
      change QuasiSeparated (pullback.fst (f ≫ q) (ICMGeometry.genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj (f ≫ q)) (𝟙 X) := by
  let D := P.tower.overDiagram ⋙ Over.forget M
  let t : D ⟶ (Functor.const P.tower.Levelᵒᵖ).obj (ICMGeometry.baseScheme O) :=
    { app i := P.tower.toBase i.unop ≫ q
      naturality i j g := by
        change P.tower.transition (leOfHom g.unop) ≫
            (P.tower.toBase j.unop ≫ q) =
          (P.tower.toBase i.unop ≫ q) ≫ 𝟙 _
        rw [← Category.assoc, P.tower.transition_over, Category.comp_id] }
  let c₀ : Cone D := (Over.forget M).mapCone P.realization.cone
  have hc₀ : IsLimit c₀ := isLimitOfPreserves (Over.forget M) P.realization.isLimit
  let c : Cone D := c₀.extend P.iso.hom
  have hc : IsLimit c := IsLimit.extendIso P.iso.hom hc₀
  have hcone : ∀ i, c.π.app i ≫ t.app i = f ≫ q := by
    intro i
    change (P.iso.hom ≫ P.realization.proj i.unop) ≫
      (P.tower.toBase i.unop ≫ q) = f ≫ q
    calc
      _ = (P.iso.hom ≫
          (P.realization.proj i.unop ≫ P.tower.toBase i.unop)) ≫ q := by
        simp only [Category.assoc]
      _ = f ≫ q := by
        rw [P.realization.proj_toBase, P.iso_hom_structureMorphism]
  haveI : ∀ {i j : P.tower.Levelᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g) := by
    intro i j g
    change IsAffineHom (P.tower.transition (leOfHom g.unop))
    letI := P.transition_finite (leOfHom g.unop)
    infer_instance
  apply RelativeNormalizationAffineTransitionLimit.genericFibreProj_isNormalization_id_of_affineTransitions
    D t c (f ≫ q) hcone hc
  · intro i
    change Smooth (P.tower.toBase i.unop ≫ q)
    letI : Smooth q := hq
    infer_instance
  · intro i j g
    change Flat (P.tower.transition (leOfHom g.unop))
    infer_instance
  · intro i j g
    exact P.tower.transition_surjective (leOfHom g.unop)

end ProEtale.FiniteTransitionProEtaleCoverData

namespace GenericFibreNormalization

/-- Identity relative normalization in the generic fibre is preserved by
an actual smooth source morphism over the fixed arithmetic base. This
applies in particular to finite étale covers and open subschemes, without
requiring an integrally closed extension ring or changing fraction fields. -/
theorem genericFibreProj_isNormalization_id_of_smooth
    {O : Type} [CommRing O] {X Y : Scheme.{0}}
    {qX : X ⟶ ICMGeometry.baseScheme O}
    {qY : Y ⟶ ICMGeometry.baseScheme O}
    (v : X ⟶ Y) (hv : v ≫ qY = qX) (hvs : Smooth v)
    (h :
      letI : QuasiCompact (ICMGeometry.genericFibreProj qY) := by
        letI := genericInclusion_quasiCompact O
        change QuasiCompact (pullback.fst qY (ICMGeometry.genericInclusion O))
        infer_instance
      letI : QuasiSeparated (ICMGeometry.genericFibreProj qY) := by
        letI := genericInclusion_quasiSeparated O
        change QuasiSeparated (pullback.fst qY (ICMGeometry.genericInclusion O))
        infer_instance
      SchemeNormalization.IsNormalizationOfIn
        (ICMGeometry.genericFibreProj qY) (𝟙 Y)) :
    letI : QuasiCompact (ICMGeometry.genericFibreProj qX) := by
      letI := genericInclusion_quasiCompact O
      change QuasiCompact (pullback.fst qX (ICMGeometry.genericInclusion O))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj qX) := by
      letI := genericInclusion_quasiSeparated O
      change QuasiSeparated (pullback.fst qX (ICMGeometry.genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj qX) (𝟙 X) := by
  letI := genericInclusion_quasiCompact O
  letI := genericInclusion_quasiSeparated O
  let j := ICMGeometry.genericFibreProj qY
  haveI : QuasiCompact j := by
    dsimp [j, ICMGeometry.genericFibreProj]
    infer_instance
  haveI : QuasiSeparated j := by
    dsimp [j, ICMGeometry.genericFibreProj]
    infer_instance
  have hj : SchemeNormalization.IsNormalizationOfIn j (𝟙 Y) := h
  obtain ⟨e, he⟩ := hj
  have hfrom : j.fromNormalization = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [he]
    simp
  letI : IsIso j.fromNormalization := hfrom ▸ inferInstance
  letI : Smooth v := hvs
  let j' := pullback.snd j v
  let d := j.normalizationPullback v ≫ pullback.snd j.fromNormalization v
  haveI : IsIso d := by
    dsimp only [d]
    infer_instance
  have hj' : SchemeNormalization.IsNormalizationOfIn j' (𝟙 X) := by
    refine ⟨(asIso d).symm, ?_⟩
    change inv d ≫ j'.fromNormalization = 𝟙 X
    rw [← Scheme.Hom.normalizationPullback_snd j v]
    change inv d ≫ d = 𝟙 X
    simp
  let s := (isPullback_genericFibreMap v hv).isoPullback
  have hs : s.hom ≫ j' = ICMGeometry.genericFibreProj qX := by
    exact (isPullback_genericFibreMap v hv).isoPullback_hom_snd
  convert SchemeNormalization.IsNormalizationOfIn.generic_precompose_iso
    j' hj' s using 1
  exact hs.symm

end GenericFibreNormalization

end VasiuICM

#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.genericFibreProj_isNormalization_id
#print axioms VasiuICM.GenericFibreNormalization.genericFibreProj_isNormalization_id_of_smooth
