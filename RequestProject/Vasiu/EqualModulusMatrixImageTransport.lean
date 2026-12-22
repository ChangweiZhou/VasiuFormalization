import RequestProject.Vasiu.DrinfeldMatrixPairAddHom
import RequestProject.Vasiu.EqualModulusCoefficientSubgroupTransport
import RequestProject.Vasiu.WeightedMatrixTwoKernelPreimage

/-! Literal equal-modulus transport of matrix images, including the common
natural scalar in a weighted matrix. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex

theorem pairAddHom_range_map_equalModulus {n m : ℕ} (h : n=m)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) (B : Matrix (Fin 2) (Fin 2) (ZMod m))
    (hAB : A.map (ZMod.castHom (dvd_of_eq h.symm) (ZMod m)) = B) :
    (pairAddHom A).range.map (equalModulusCoefficientMap h.symm) = (pairAddHom B).range := by
  subst m
  have hself : A.map (ZMod.castHom (dvd_of_eq (rfl : n=n)) (ZMod n)) = A := by
    ext i j
    simp
  have hB : A=B := hself.symm.trans hAB
  simpa only [equalModulusCoefficientMap_self,AddSubgroup.map_id] using!
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod n) => (pairAddHom M).range) hB

theorem weightedMatrixTwo_map_of_weighted_eq {n m : ℕ} (h : n=m)
    (e d e' d' s : ℕ)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) (B : Matrix (Fin 2) (Fin 2) (ZMod m))
    (hAB : (weightedDiagonalTwo e*A*weightedDiagonalTwo d).map
      (ZMod.castHom (dvd_of_eq h.symm) (ZMod m)) = weightedDiagonalTwo e'*B*weightedDiagonalTwo d') :
    (weightedMatrixTwo e d s A).map (ZMod.castHom (dvd_of_eq h.symm) (ZMod m)) =
      weightedMatrixTwo e' d' s B := by
  ext i j
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M i j) hAB
  simpa only [weightedMatrixTwo,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_natCast]
    using congrArg (fun x : ZMod m => (s : ZMod m)*x) hh

end VasiuICM
#print axioms VasiuICM.pairAddHom_range_map_equalModulus
#print axioms VasiuICM.weightedMatrixTwo_map_of_weighted_eq
