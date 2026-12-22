import RequestProject.Vasiu.DoubleWeightedMatrixRelation
import RequestProject.Vasiu.GeneralLinearResidueMapComposition

/-! Normalize equal numerical moduli without changing any coefficient algebra. -/
noncomputable section
namespace VasiuICM

theorem doubleWeighted_relation_equalModulus {n m a b : ℕ}
    (hn : n=a) (hm : m=b) (hnm : n=m) (hab : a=b)
    (e d e' d' : ℕ)
    (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod n))
    (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (hW : (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d).map
      (ZMod.castHom (dvd_of_eq hnm.symm) (ZMod m)) =
      weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d') :
    (weightedDiagonalTwo e *
      (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn.symm) (ZMod a)) F).val *
      weightedDiagonalTwo d).map (ZMod.castHom (dvd_of_eq hab.symm) (ZMod b)) =
      weightedDiagonalTwo e' *
      (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hm.symm) (ZMod b)) F').val *
      weightedDiagonalTwo d' := by
  subst a
  subst b
  simpa only [ZMod.castHom_self, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply] using! hW

end VasiuICM
#print axioms VasiuICM.doubleWeighted_relation_equalModulus
