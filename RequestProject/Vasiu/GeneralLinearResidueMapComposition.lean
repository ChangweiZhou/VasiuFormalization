import RequestProject.Vasiu.OriginalThreeKernelReduction

/-! Literal GL residue composition, including separately named divisibility
proofs. No transport of coefficient algebras occurs. -/
noncomputable section
namespace VasiuICM

theorem generalLinearResidueMap_comp {k m n : ℕ}
    (hkm : k ∣ m) (hmn : m ∣ n) (hkn : k ∣ n)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hkm (ZMod k))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hmn (ZMod m)) A) =
    Matrix.GeneralLinearGroup.map (ZMod.castHom hkn (ZMod k)) A := by
  rw [← Matrix.GeneralLinearGroup.map_comp_apply,
    ← Matrix.GeneralLinearGroup.map_comp, ZMod.castHom_comp]

end VasiuICM
#print axioms VasiuICM.generalLinearResidueMap_comp
