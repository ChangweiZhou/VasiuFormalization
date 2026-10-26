import RequestProject.Vasiu.TargetOverlapDifferentialGenerators

/-! Literal coefficient formulas for original chart differential sections.
These are statements about restrictions in the original differential sheaf. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

lemma targetOverlapDifferentialCoefficient_smul (K : Type u) [Field K]
    (c : Γ(P1Proj K,targetOverlap K)) (s : Γ((p1Struct K).kaehler,targetOverlap K)) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapDifferentialCoefficient K (c • s) =
      overlapLaurentAlgEquiv K c * targetOverlapDifferentialCoefficient K s := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  change overlapLaurentAlgEquiv K (targetOverlapCoefficientInSectionRing K (c • s)) =
    overlapLaurentAlgEquiv K c * overlapLaurentAlgEquiv K (targetOverlapCoefficientInSectionRing K s)
  rw [map_smul, smul_eq_mul, map_mul]

lemma targetOverlap_zero_polynomial_form (K : Type u) [Field K] (p : Polynomial K) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapDifferentialCoefficient K
      ((p1Struct K).kaehler.presheaf.map (homOfLE (show targetOverlap K ≤ U₀ K from inf_le_left)).op
        (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p •
          chartDifferentialGenerator K 0 1 zero_ne_one_fin2)) = Polynomial.toLaurent p := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  rw [Scheme.Modules.map_smul, targetOverlapDifferentialCoefficient_smul,
    targetOverlap_generator_zero, mul_one]
  exact overlapLaurentAlgEquiv_zero_restriction K p

lemma targetOverlap_one_polynomial_form (K : Type u) [Field K] (p : Polynomial K) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapDifferentialCoefficient K
      ((p1Struct K).kaehler.presheaf.map (homOfLE (show targetOverlap K ≤ U₁ K from inf_le_right)).op
        (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 p •
          chartDifferentialGenerator K 1 0 one_ne_zero_fin2)) =
      -LaurentPolynomial.T (-2) * LaurentPolynomial.invert (Polynomial.toLaurent p) := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  rw [Scheme.Modules.map_smul, targetOverlapDifferentialCoefficient_smul,
    targetOverlap_generator_one]
  rw [show overlapLaurentAlgEquiv K ((P1Proj K).presheaf.map
      (homOfLE (show targetOverlap K ≤ U₁ K from inf_le_right)).op
        (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 p)) =
      LaurentPolynomial.invert (Polynomial.toLaurent p) from
    overlapLaurentAlgEquiv_one_restriction K p]
  exact mul_comm _ _

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.targetOverlap_zero_polynomial_form
#print axioms VasiuICM.ProjectiveLine.targetOverlap_one_polynomial_form
