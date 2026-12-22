import RequestProject.Vasiu.NativeBasisIdealClassifyingMap
import RequestProject.Vasiu.ProperGenericSectionValuationExtension
import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality

/-! An ACTUAL generic full basis extends to a full basis of the SAME good
relative curve group over a valuation ring. Properness is applied to the
constructed finite native basis cut, so no integral basis or extension is
assumed. This is not a higher-dimensional extension-property assertion. -/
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
  {n : ℕ} [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]

theorem genericBasis_exists_integral_basis (hn : 2 ≤ n)
    (P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R K))) G.hom)
    (hb : G.IsDrinfeldBasisOver n (Spec.map (CommRingCat.ofHom (algebraMap R K))) P Q) :
    ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom,
      G.IsDrinfeldBasisOver n (𝟙 _) A B ∧
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ A.val = P.val ∧
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ B.val = Q.val := by
  let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
  letI : IsFinite (G.basisIdealBase n) := (G.basisIdeal_finiteEtale n).1
  obtain ⟨s,hs,hu⟩ := properGenericSection_existsUnique_extension R K (G.basisIdealBase n)
    (G.basisIdealClassifyingMap η hn P Q hb)
    (G.basisIdealClassifyingMap_over η hn P Q hb)
  let A := schemeHomOverComp s hs.2 (G.basisIdealFirst n)
  let B := schemeHomOverComp s hs.2 (G.basisIdealSecond n)
  refine ⟨A,B,?_,?_,?_⟩
  · exact (G.basisIdeal_basis n).test_natural G (G.basisIdealBase n) (𝟙 _) s hs.2
      n (G.basisIdealFirst n) (G.basisIdealSecond n)
  · change η ≫ s ≫ (G.basisIdealFirst n).val = P.val
    rw [← Category.assoc, hs.1, basisIdealClassifyingMap_first]
  · change η ≫ s ≫ (G.basisIdealSecond n).val = Q.val
    rw [← Category.assoc, hs.1, basisIdealClassifyingMap_second]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.genericBasis_exists_integral_basis
