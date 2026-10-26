import RequestProject.Vasiu.TargetOverlapDifferentialRestrictionCoefficients
import RequestProject.Vasiu.LaurentChartResidueVanishing

/-! The constructed residue kills both actual original differential chart
restrictions. This supplies the numerical MV descent hypotheses, not merely
an abstract Laurent quotient calculation. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.ProjectiveLine

theorem targetOverlapResidue_zeroRestriction (K : Type u) [Field K]
    (s : Γ((p1Struct K).kaehler,U₀ K)) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapResidue K
      ((p1Struct K).kaehler.presheaf.map (homOfLE (show targetOverlap K ≤ U₀ K from inf_le_left)).op s) = 0 := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  obtain ⟨p,hp⟩ := exists_chartDifferential_polynomialCoefficient K 0 1 zero_ne_one_fin2 s
  rw [hp, targetOverlapResidue_apply, targetOverlap_zero_polynomial_form]
  exact polynomial_toLaurent_residue_zero p

theorem targetOverlapResidue_oneRestriction (K : Type u) [Field K]
    (s : Γ((p1Struct K).kaehler,U₁ K)) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapResidue K
      ((p1Struct K).kaehler.presheaf.map (homOfLE (show targetOverlap K ≤ U₁ K from inf_le_right)).op s) = 0 := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  obtain ⟨p,hp⟩ := exists_chartDifferential_polynomialCoefficient K 1 0 one_ne_zero_fin2 s
  rw [hp, targetOverlapResidue_apply, targetOverlap_one_polynomial_form]
  exact infinity_polynomial_differential_residue_zero p

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.targetOverlapResidue_zeroRestriction
#print axioms VasiuICM.ProjectiveLine.targetOverlapResidue_oneRestriction
