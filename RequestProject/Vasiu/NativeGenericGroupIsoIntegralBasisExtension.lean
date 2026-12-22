import RequestProject.Vasiu.NativeGenericGroupIsoBasisTransfer
import RequestProject.Vasiu.NativeFiniteEtaleBasisValuationExtension

/-! Integral full markings on the SAME produced model, with exact generic
readback through the given ACTUAL generic group-object isomorphism. The
integral basis is constructed by the proper native basis cut. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  (H : CommGroupSchemeOver (Spec (CommRingCat.of K)))
  (E : Grp.mk (G.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).overObj ≅
    Grp.mk H.overObj)
  {n : ℕ} [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]

theorem genericGroupIso_exists_integral_basis (hn : 2 ≤ n)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) H.hom)
    (hb : H.IsDrinfeldBasisOver n (𝟙 _) P Q) :
    let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
    ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom,
      G.IsDrinfeldBasisOver n (𝟙 _) A B ∧
      (G.baseChange η).groupObjectIsoSection H E (𝟙 _)
        (G.baseChangeLiftSection η (schemeHomOverComp η (Category.comp_id η) A)) = P ∧
      (G.baseChange η).groupObjectIsoSection H E (𝟙 _)
        (G.baseChangeLiftSection η (schemeHomOverComp η (Category.comp_id η) B)) = Q := by
  let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hp := G.genericIsoProjectSection_basis η H E n P Q hb
  obtain ⟨A,B,hAB,hA,hB⟩ := genericBasis_exists_integral_basis R K G hn
    (G.genericIsoProjectSection η H E P) (G.genericIsoProjectSection η H E Q) hp
  have hAP : schemeHomOverComp η (Category.comp_id η) A =
      G.genericIsoProjectSection η H E P := Subtype.ext hA
  have hBQ : schemeHomOverComp η (Category.comp_id η) B =
      G.genericIsoProjectSection η H E Q := Subtype.ext hB
  refine ⟨A,B,hAB,?_,?_⟩
  · rw [hAP]
    exact G.genericIsoProjectSection_lift_readback η H E P
  · rw [hBQ]
    exact G.genericIsoProjectSection_lift_readback η H E Q

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.genericGroupIso_exists_integral_basis
