import RequestProject.Foundations.RelativeIntegralClosureAffineLimit
import RequestProject.Foundations.RelativeNormalizationAffineCover
import RequestProject.Foundations.GenericFibreNormalization
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Relative normalization of an inverse limit of smooth affine schemes

The maps in this file are the actual maps of sections and the actual generic
fibre projections. The all-level scheme is only assumed to be a limit. In
particular no smoothness or finite-presentation property of that limit is
used.

The final theorem is the affine-chart step for an affine-transition tower.
To apply it to a nonaffine tower, one must still restrict to the inverse
images of affine opens at a fixed level, reindex the corresponding tail,
and use `isNormalizationOfIn_id_of_isIntegrallyClosedIn_affineCover`.
No assertion that the present weak `FiniteEtaleTower` interface supplies
finite or affine transitions is made here.

This file is a source draft pending its owner's focused Lean check.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace VasiuICM.RelativeNormalizationAffineLimit

open GenericFibreNormalization

universe u

section GenericFibre

variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {O : Type} [CommRing O]
  (D : ιᵒᵖ ⥤ Scheme.{0})
  (t : D ⟶ (Functor.const ιᵒᵖ).obj (ICMGeometry.baseScheme O))

/-- The actual generic fibres of the actual finite stages. -/
noncomputable def genericDiagram : ιᵒᵖ ⥤ Scheme.{0} where
  obj i := ICMGeometry.genericFibre (t.app i)
  map {i j} f := ICMGeometry.genericFibreMap (D.map f) (by simpa using! t.naturality f)
  map_id i := by
    apply ICMGeometry.genericFibre_hom_ext <;> simp
  map_comp f g := by
    apply ICMGeometry.genericFibre_hom_ext <;> simp [Functor.map_comp]

/-- The actual generic-fibre projections form a map of diagrams. -/
noncomputable def genericDiagramToModel : genericDiagram D t ⟶ D where
  app i := ICMGeometry.genericFibreProj (t.app i)
  naturality i j f :=
    ICMGeometry.genericFibreMap_proj (D.map f) (by simpa using! t.naturality f)

variable (c : Cone D) (q : c.pt ⟶ ICMGeometry.baseScheme O)
  (hq : ∀ i, c.π.app i ≫ t.app i = q)

/-- The actual generic fibre of the limiting scheme, with its canonical
maps to the generic fibres of the finite stages. -/
noncomputable def genericCone : Cone (genericDiagram D t) where
  pt := ICMGeometry.genericFibre q
  π :=
    { app i := ICMGeometry.genericFibreMap (c.π.app i) (hq i)
      naturality i j f := by
        apply ICMGeometry.genericFibre_hom_ext <;> simp [genericDiagram, Category.assoc] }

/-- Generic fibre commutes with this actual limit. No smoothness of the
limit is involved; the proof is the connected-limit pullback theorem. -/
noncomputable def isLimitGenericCone (hc : IsLimit c) :
    IsLimit (genericCone D t c q hq) := by
  letI : IsConnected ιᵒᵖ := IsCofiltered.isConnected _
  refine isLimitOfIsPullbackOfIsConnected (genericDiagramToModel D t)
    (genericCone D t c q hq) c
    { hom := ICMGeometry.genericFibreProj q
      w i := by
        change ICMGeometry.genericFibreProj q ≫ c.π.app i =
          ICMGeometry.genericFibreMap (c.π.app i) (hq i) ≫
            ICMGeometry.genericFibreProj (t.app i)
        exact (ICMGeometry.genericFibreMap_proj (c.π.app i) (hq i)).symm }
    ?_ hc
  intro i
  change IsPullback (ICMGeometry.genericFibreMap (c.π.app i) (hq i))
    (ICMGeometry.genericFibreProj q) (ICMGeometry.genericFibreProj (t.app i))
    (c.π.app i)
  exact GenericFibreNormalization.isPullback_genericFibreMap (c.π.app i) (hq i)

variable [IsDomain O] [IsIntegrallyClosed O]
  [∀ i, IsAffine (D.obj i)]

include hq in
/-- An actual inverse limit of smooth affine schemes with flat surjective
transitions is its own relative normalization in its actual generic fibre.
The smoothness hypotheses are exclusively at finite stages. Finite étale
surjective transitions are a special case. -/
theorem genericFibreProj_isNormalization_id_of_affine_isLimit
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
  letI := genericInclusion_quasiCompact O
  letI := genericInclusion_quasiSeparated O
  letI : IsAffineHom (ICMGeometry.genericInclusion O) := by
    change IsAffineHom (Spec.map _)
    infer_instance
  haveI (i : ιᵒᵖ) : IsAffineHom (ICMGeometry.genericFibreProj (t.app i)) := by
    change IsAffineHom (pullback.fst (t.app i) (ICMGeometry.genericInclusion O))
    exact MorphismProperty.pullback_fst _ _ inferInstance
  haveI (i : ιᵒᵖ) : QuasiCompact (ICMGeometry.genericFibreProj (t.app i)) := by
    infer_instance
  haveI (i : ιᵒᵖ) : QuasiSeparated (ICMGeometry.genericFibreProj (t.app i)) := by
    infer_instance
  haveI (i : ιᵒᵖ) : IsAffine ((genericDiagram D t).obj i) :=
    isAffine_of_isAffineHom (ICMGeometry.genericFibreProj (t.app i))
  haveI : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let p := ICMGeometry.genericFibreProj q
  haveI : QuasiCompact p := by dsimp [p, ICMGeometry.genericFibreProj]; infer_instance
  haveI : QuasiSeparated p := by dsimp [p, ICMGeometry.genericFibreProj]; infer_instance
  have hD : ∀ {i j} (f : i ⟶ j), Function.Injective (D.map f).appTop := by
    intro i j f
    exact ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (D.map f)).mp
      ⟨hflat f, hsurj f⟩).injective
  have hE : ∀ {i j} (f : i ⟶ j),
      Function.Injective ((genericDiagram D t).map f).appTop := by
    intro i j f
    letI : Flat (D.map f) := hflat f
    letI : Surjective (D.map f) := hsurj f
    have hpb := GenericFibreNormalization.isPullback_genericFibreMap (D.map f)
      (show D.map f ≫ t.app j = t.app i by simpa using! t.naturality f)
    haveI : Flat ((genericDiagram D t).map f) :=
      MorphismProperty.of_isPullback hpb.flip inferInstance
    haveI : Surjective ((genericDiagram D t).map f) :=
      MorphismProperty.of_isPullback hpb.flip inferInstance
    exact ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
      ⟨inferInstance, inferInstance⟩).injective
  have hp (i : ιᵒᵖ) :
      (genericCone D t c q hq).π.app i ≫ (genericDiagramToModel D t).app i =
        p ≫ c.π.app i := by
    change ICMGeometry.genericFibreMap (c.π.app i) (hq i) ≫
      ICMGeometry.genericFibreProj (t.app i) =
        ICMGeometry.genericFibreProj q ≫ c.π.app i
    exact ICMGeometry.genericFibreMap_proj (c.π.app i) (hq i)
  have hclosed : letI := p.appTop.hom.toAlgebra
      IsIntegrallyClosedIn Γ(c.pt, ⊤) Γ(ICMGeometry.genericFibre q, ⊤) := by
    apply isIntegrallyClosedIn_appTop_of_isLimit (genericDiagramToModel D t)
      c (genericCone D t c q hq) hc (isLimitGenericCone D t c q hq hc)
      p hp hD hE
    intro i
    exact SchemeNormalization.isIntegrallyClosedIn_of_isNormalizationOfIn_id
      (ICMGeometry.genericFibreProj (t.app i))
      (smooth_genericFibreProj_isNormalization_id (t.app i) (hsmooth i))
      (isAffineOpen_top _)
  exact SchemeNormalization.isNormalizationOfIn_id_of_isIntegrallyClosedIn_affineCover
    p (fun _ : Unit => ⊤) (fun _ => isAffineOpen_top _) (by simp)
    (fun _ => hclosed)

end GenericFibre
end VasiuICM.RelativeNormalizationAffineLimit

#print axioms VasiuICM.RelativeNormalizationAffineLimit.isLimitGenericCone
#print axioms VasiuICM.RelativeNormalizationAffineLimit.genericFibreProj_isNormalization_id_of_affine_isLimit
