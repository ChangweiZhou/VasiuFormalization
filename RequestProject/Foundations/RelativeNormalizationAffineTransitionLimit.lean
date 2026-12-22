import RequestProject.Foundations.RelativeNormalizationAffineLimit
import RequestProject.Foundations.AffineTransitionCharts

/-!
# Relative normalization for affine-transition inverse limits

This file supplies the nonaffine reduction of the affine-limit theorem.
For a fixed stage and an affine open there, the actual inverse images form
an affine diagram over the directed tail. The tail is explicitly equivalent
to the over category used in Mathlib's `opensDiagram`, so the actual open
subscheme of the limit is its actual limit. Flatness and surjectivity of the
restricted transitions are obtained by pullback, and finite-stage smoothness
by restriction to an open subscheme.

The global theorem assumes affine, flat, surjective transitions. Finite
étale surjective transitions supply these assumptions, but the existing
weak `FiniteEtaleTower` interface does not yet retain their finiteness. This
file does not replace that outstanding producer/interface correction.

Source draft: no focused Lean check has yet been run on this file.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace VasiuICM.RelativeNormalizationAffineTransitionLimit

open GenericFibreNormalization

open RelativeNormalizationAffineLimit

universe u

section Structures

variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {O : Type} [CommRing O]
  (D : ιᵒᵖ ⥤ Scheme.{0})
  (t : D ⟶ (Functor.const ιᵒᵖ).obj (ICMGeometry.baseScheme O))
  (c : Cone D) (q : c.pt ⟶ ICMGeometry.baseScheme O)
  (hq : ∀ i, c.π.app i ≫ t.app i = q)
  (i : ι) (U : (D.obj (Opposite.op i)).Opens)

/-- The chart stages retain their actual structure maps to the fixed base. -/
def tailOpensStructure : tailOpensDiagram D i U ⟶
    (Functor.const (Tail i)ᵒᵖ).obj (ICMGeometry.baseScheme O) :=
  Functor.whiskerLeft (tailToOver i) (opensDiagramι D (Opposite.op i) U) ≫
    Functor.whiskerLeft (tailToOver i ⋙ Over.forget (Opposite.op i)) t

include hq in
/-- The actual open chart of the cone point is a cone over the same fixed
base, with no new structure morphism chosen. -/
theorem tailOpensCone_over (j : (Tail i)ᵒᵖ) :
    (tailOpensCone D c i U).π.app j ≫ (tailOpensStructure D t i U).app j =
      (c.π.app (Opposite.op i) ⁻¹ᵁ U).ι ≫ q := by
  simp [tailOpensCone, tailOpensStructure, opensCone, opensDiagramι,
    Category.assoc, hq]

variable [IsDomain O] [IsIntegrallyClosed O]
  [∀ {j k} (f : j ⟶ k), IsAffineHom (D.map f)]

include hq in
/-- The generic-fibre identity normalization theorem on each actual inverse
image of an affine open at a finite stage. -/
theorem genericFibreProj_isNormalization_id_on_chart
    (hc : IsLimit c) (hU : IsAffineOpen U)
    (hsmooth : ∀ j, Smooth (t.app j))
    (hflat : ∀ {j k} (f : j ⟶ k), Flat (D.map f))
    (hsurj : ∀ {j k} (f : j ⟶ k), Surjective (D.map f)) :
    let qU := (c.π.app (Opposite.op i) ⁻¹ᵁ U).ι ≫ q
    letI : QuasiCompact (ICMGeometry.genericFibreProj qU) := by
      letI := genericInclusion_quasiCompact O
      change QuasiCompact (pullback.fst qU (ICMGeometry.genericInclusion O))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj qU) := by
      letI := genericInclusion_quasiSeparated O
      change QuasiSeparated (pullback.fst qU (ICMGeometry.genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj qU) (𝟙 _) := by
  haveI (j : (Tail i)ᵒᵖ) : IsAffine ((tailOpensDiagram D i U).obj j) :=
    isAffine_tailOpensDiagram_obj D i U hU j
  apply genericFibreProj_isNormalization_id_of_affine_isLimit
    (tailOpensDiagram D i U) (tailOpensStructure D t i U)
    (tailOpensCone D c i U) ((c.π.app (Opposite.op i) ⁻¹ᵁ U).ι ≫ q)
    (tailOpensCone_over D t c q hq i U) (isLimitTailOpensCone D c i U hc)
  · intro j
    letI := hsmooth ((tailToOver i).obj j).left
    change Smooth ((D.map ((tailToOver i).obj j).hom ⁻¹ᵁ U).ι ≫
      t.app ((tailToOver i).obj j).left)
    infer_instance
  · intro j k f
    exact MorphismProperty.of_isPullback
      (isPullback_opensDiagram_map D i U ((tailToOver i).map f)).flip
      (hflat ((tailToOver i).map f).left)
  · intro j k f
    exact MorphismProperty.of_isPullback
      (isPullback_opensDiagram_map D i U ((tailToOver i).map f)).flip
      (hsurj ((tailToOver i).map f).left)

end Structures

section GenericRestriction

variable {O : Type} [CommRing O] {Y : Scheme.{0}}
  (q : Y ⟶ ICMGeometry.baseScheme O) (U : Y.Opens)

/-- The generic fibre of an open subscheme is the actual inverse image of
that open under the global generic-fibre projection. -/
def genericRestrictIso : ICMGeometry.genericFibre (U.ι ≫ q) ≅
    (ICMGeometry.genericFibreProj q ⁻¹ᵁ U).toScheme :=
  (GenericFibreNormalization.isPullback_genericFibreMap U.ι rfl).flip.isoIsPullback _ _
    (isPullback_morphismRestrict (ICMGeometry.genericFibreProj q) U)

@[reassoc (attr := simp)]
theorem genericRestrictIso_inv_proj :
    (genericRestrictIso q U).inv ≫ ICMGeometry.genericFibreProj (U.ι ≫ q) =
      ICMGeometry.genericFibreProj q ∣_ U :=
  by simp [genericRestrictIso]

/-- Chart-level identity normalization yields relative integral closedness
for the actual sheaf sections on that chart. The comparison uses the actual
restriction arrow, not an unspecified isomorphism of rings. -/
theorem isIntegrallyClosedIn_app_of_generic_chart_normalization
    (hU : IsAffineOpen U)
    (h :
      letI : QuasiCompact (ICMGeometry.genericFibreProj (U.ι ≫ q)) := by
        letI := genericInclusion_quasiCompact O
        change QuasiCompact (pullback.fst _ (ICMGeometry.genericInclusion O))
        infer_instance
      letI : QuasiSeparated (ICMGeometry.genericFibreProj (U.ι ≫ q)) := by
        letI := genericInclusion_quasiSeparated O
        change QuasiSeparated (pullback.fst _ (ICMGeometry.genericInclusion O))
        infer_instance
      SchemeNormalization.IsNormalizationOfIn
        (ICMGeometry.genericFibreProj (U.ι ≫ q)) (𝟙 U.toScheme)) :
    letI := ((ICMGeometry.genericFibreProj q).app U).hom.toAlgebra
    IsIntegrallyClosedIn Γ(Y, U)
      Γ(ICMGeometry.genericFibre q, ICMGeometry.genericFibreProj q ⁻¹ᵁ U) := by
  letI := genericInclusion_quasiCompact O
  letI := genericInclusion_quasiSeparated O
  let p := ICMGeometry.genericFibreProj q
  haveI : QuasiCompact p := by dsimp [p, ICMGeometry.genericFibreProj]; infer_instance
  haveI : QuasiSeparated p := by dsimp [p, ICMGeometry.genericFibreProj]; infer_instance
  let j := ICMGeometry.genericFibreProj (U.ι ≫ q)
  haveI : QuasiCompact j := by dsimp [j, ICMGeometry.genericFibreProj]; infer_instance
  haveI : QuasiSeparated j := by dsimp [j, ICMGeometry.genericFibreProj]; infer_instance
  have hsource : SchemeNormalization.IsNormalizationOfIn j (𝟙 U.toScheme) := h
  have hres : SchemeNormalization.IsNormalizationOfIn (p ∣_ U) (𝟙 U.toScheme) := by
    have hh := SchemeNormalization.IsNormalizationOfIn.generic_precompose_iso
      j hsource (genericRestrictIso q U).symm
    dsimp only [j] at hh
    simpa only [Iso.symm_hom, genericRestrictIso_inv_proj] using! hh
  haveI : IsAffine U.toScheme := hU
  have hclosed := SchemeNormalization.isIntegrallyClosedIn_of_isNormalizationOfIn_id
    (p ∣_ U) hres (isAffineOpen_top _)
  apply isIntegrallyClosedIn_of_ringEquiv (p ∣_ U).appTop.hom (p.app U).hom
    U.topIso.commRingCatIsoToRingEquiv
    (p ⁻¹ᵁ U).topIso.commRingCatIsoToRingEquiv _ hclosed
  have hw : U.topIso.hom ≫ p.appLE U (p ⁻¹ᵁ U) le_rfl =
      (p.resLE U (p ⁻¹ᵁ U) le_rfl).appTop ≫ (p ⁻¹ᵁ U).topIso.hom :=
    (arrowResLEAppIso p U (p ⁻¹ᵁ U) le_rfl).hom.w
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at hw
  ext x
  exact congrArg (fun f : Γ(U, ⊤) ⟶ Γ(ICMGeometry.genericFibre q, p ⁻¹ᵁ U) =>
    f.hom x) hw.symm

end GenericRestriction

section Global

variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
  (D : ιᵒᵖ ⥤ Scheme.{0})
  (t : D ⟶ (Functor.const ιᵒᵖ).obj (ICMGeometry.baseScheme O))
  (c : Cone D) (q : c.pt ⟶ ICMGeometry.baseScheme O)
  (hq : ∀ i, c.π.app i ≫ t.app i = q)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

include hq in
/-- An actual inverse limit of smooth schemes with affine, flat, surjective
transitions is its own relative normalization in its actual generic fibre.
No affine, smooth, or finite-presentation hypothesis is placed on the limit.
In particular, this applies to actual finite étale surjective towers once
the transition finiteness is retained by their producer. -/
theorem genericFibreProj_isNormalization_id_of_affineTransitions
    (hc : IsLimit c) (hsmooth : ∀ i, Smooth (t.app i))
    (hflat : ∀ {i j} (f : i ⟶ j), Flat (D.map f))
    (hsurj : ∀ {i j} (f : i ⟶ j), Surjective (D.map f)) :
    letI : QuasiCompact (ICMGeometry.genericFibreProj q) := by
      letI := genericInclusion_quasiCompact O
      change QuasiCompact (pullback.fst q (ICMGeometry.genericInclusion O))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj q) := by
      letI := genericInclusion_quasiSeparated O
      change QuasiSeparated (pullback.fst q (ICMGeometry.genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj q) (𝟙 c.pt) := by
  classical
  letI := genericInclusion_quasiCompact O
  letI := genericInclusion_quasiSeparated O
  let p := ICMGeometry.genericFibreProj q
  haveI : QuasiCompact p := by dsimp [p, ICMGeometry.genericFibreProj]; infer_instance
  haveI : QuasiSeparated p := by dsimp [p, ICMGeometry.genericFibreProj]; infer_instance
  let i : ι := Classical.arbitrary ι
  let 𝒰 := (D.obj (Opposite.op i)).affineCover
  let W (j : 𝒰.I₀) := c.π.app (Opposite.op i) ⁻¹ᵁ (𝒰.f j).opensRange
  haveI : IsAffineHom (c.π.app (Opposite.op i)) := isAffineHom_π_app D c hc _
  have hW (j : 𝒰.I₀) : IsAffineOpen (W j) :=
    (isAffineOpen_opensRange (𝒰.f j)).preimage _
  have hcover : iSup W = ⊤ :=
    (c.π.app (Opposite.op i)).iSup_preimage_eq_top 𝒰.iSup_opensRange
  apply SchemeNormalization.isNormalizationOfIn_id_of_isIntegrallyClosedIn_affineCover
    p W hW hcover
  intro j
  apply isIntegrallyClosedIn_app_of_generic_chart_normalization q (W j) (hW j)
  exact genericFibreProj_isNormalization_id_on_chart D t c q hq i
    (𝒰.f j).opensRange hc (isAffineOpen_opensRange (𝒰.f j)) hsmooth hflat hsurj

end Global
end VasiuICM.RelativeNormalizationAffineTransitionLimit

#print axioms VasiuICM.RelativeNormalizationAffineTransitionLimit.genericFibreProj_isNormalization_id_on_chart
#print axioms VasiuICM.RelativeNormalizationAffineTransitionLimit.isIntegrallyClosedIn_app_of_generic_chart_normalization
#print axioms VasiuICM.RelativeNormalizationAffineTransitionLimit.genericFibreProj_isNormalization_id_of_affineTransitions
