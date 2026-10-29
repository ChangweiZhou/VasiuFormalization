import RequestProject.Vasiu.StandardModularIntegralMatrixResidueThree

/-! Literal principal-level right correction for integral representatives. -/
namespace VasiuICM

 theorem integralPrincipalThree_right_correction
    (a k l : generalLinearTwoMatrixIntegralSubgroup)
    (h : integralMatrixModThree a * integralMatrixModThree k = integralMatrixModThree l) :
    ∃ u : generalLinearTwoMatrixPrincipalLevel 3,
      l.val = a.val * k.val * u.val := by
  let u := k⁻¹ * a⁻¹ * l
  have hu : integralMatrixModThree u = 1 := by
    dsimp only [u]
    rw [map_mul,map_mul,map_inv,map_inv,←h]
    group
  have hup : u.val ∈ generalLinearTwoMatrixPrincipalLevel 3 :=
    ⟨u.property,(integralMatrixModThree_eq_one_iff u).mp hu⟩
  refine ⟨⟨u.val,hup⟩,?_⟩
  change l.val = a.val * k.val * (k.val⁻¹ * a.val⁻¹ * l.val)
  group

end VasiuICM
#print axioms VasiuICM.integralPrincipalThree_right_correction
