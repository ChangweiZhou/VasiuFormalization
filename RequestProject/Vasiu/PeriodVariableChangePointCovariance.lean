import RequestProject.Vasiu.PeriodLatticeHomothetyCoordinates
import RequestProject.Vasiu.ShortVariableChangeVanishing

/-! Point covariance for the SAME supplied change of short period models.
The parameter is multiplied by C.u, not C.u inverse; the inverse scale is
used only to describe the source lattice as a scaled target lattice. -/
noncomputable section
namespace VasiuICM.PeriodLatticeVariableChangeWitness
open WeierstrassCurve StandardModularFineLevelThreeScheme PeriodLatticeRigidity

 theorem lattice_mem_variableChange {L K : PeriodPair}
    (C : VariableChange ℂ) (hC : C • L.weierstrassCurveFLT = K.weierstrassCurveFLT) (w : ℂ) :
    w ∈ L.lattice ↔ (C.u : ℂ)*w ∈ K.lattice := by
  have he := lattice_eq_scalePair_of_variableChange C hC
  have hm := mem_scalePair_iff (↑C.u⁻¹ : ℂ) (Units.ne_zero C.u⁻¹) K ((C.u : ℂ)*w)
  rw [←he] at hm
  simpa only [←mul_assoc,Units.inv_mul,one_mul] using! hm.symm

 theorem affine_toPoint_of_variableChange {L K : PeriodPair}
    (C : VariableChange ℂ) (hC : C • L.weierstrassCurveFLT = K.weierstrassCurveFLT)
    (hL : L.DiscriminantNeZero) (hK : K.DiscriminantNeZero)
    {w x y : ℂ} (hP : L.weierstrassCurveFLT.toAffine.Nonsingular x y)
    (hp : Affine.Point.some _ _ hP = L.toPoint hL w) :
    ∃ hQ : K.weierstrassCurveFLT.toAffine.Nonsingular (variableChangeX C x) (variableChangeY C x y),
      Affine.Point.some _ _ hQ = K.toPoint hK ((C.u : ℂ)*w) := by
  obtain ⟨hs,hr,ht⟩ := variableChange_short_coefficients_vanish C
    (-L.g₂/4) (-L.g₃/4) (-K.g₂/4) (-K.g₃/4) hC
  have hv : (⟨Units.mk0 (C.u : ℂ) (Units.ne_zero C.u),0,0,0⟩ : VariableChange ℂ) = C := by
    apply VariableChange.ext
    · apply Units.ext
      rfl
    · exact hr.symm
    · exact hs.symm
    · exact ht.symm
  have h := PeriodLatticeHomothetyCoordinates.affine_toPoint_of_homothety
    (L := K) (K := L) (s := (C.u : ℂ)) (Units.ne_zero C.u)
    (lattice_mem_variableChange C hC) hL hK hP hp
  dsimp only at h
  rw [hv] at h
  exact h

end VasiuICM.PeriodLatticeVariableChangeWitness
#print axioms VasiuICM.PeriodLatticeVariableChangeWitness.affine_toPoint_of_variableChange
