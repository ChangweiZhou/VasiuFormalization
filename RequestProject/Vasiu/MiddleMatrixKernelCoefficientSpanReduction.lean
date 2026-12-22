import RequestProject.Vasiu.MiddleCyclicCoefficientSpanLiftIndependence
import RequestProject.Vasiu.MiddleCyclicCoefficientSmallResidueShift

/-! Two genuinely different middle matrices with equal first-column
reduction modulo d yield the same actual finite coefficient subgroup. -/
namespace VasiuICM

theorem middleCyclicCoefficientSpan_small_residue (e m s d : ℕ) (hms : m=s*d)
    (a b a' b' : ℤ)
    (ha : (a : ZMod d) = (a' : ZMod d)) (hb : (b : ZMod d) = (b' : ZMod d)) :
    middleCyclicCoefficientSpan e m s a b = middleCyclicCoefficientSpan e m s a' b' := by
  obtain ⟨k,hk⟩ := middleCyclicCoefficientSecond_exists_small_shift e m s d hms a b a' b' ha hb
  exact twoGeneratorAdditiveSpan_eq_of_shift _ _ _ k hk

theorem middleMatrixDegree_dvd (d N : ℕ) : d ∣ 3*(d*N) := by
  refine ⟨3*N,?_⟩
  ring

theorem middleMatrixKernelCoefficientSpan_eq_of_firstColumn_reduction
    (e d N : ℕ) [NeZero (3*(d*N))]
    (C C' : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N))))
    (h0 : ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C 0 0) =
      ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C' 0 0))
    (h1 : ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C 1 0) =
      ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C' 1 0)) :
    middleMatrixKernelCoefficientSpan e d N C = middleMatrixKernelCoefficientSpan e d N C' := by
  apply middleCyclicCoefficientSpan_small_residue e (3*(d*N)) (3*N) d (by ring)
  · simpa only [Int.cast_natCast,ZMod.castHom_apply,ZMod.cast_eq_val] using! h0
  · simpa only [Int.cast_natCast,ZMod.castHom_apply,ZMod.cast_eq_val] using! h1

end VasiuICM
#print axioms VasiuICM.middleCyclicCoefficientSpan_small_residue
#print axioms VasiuICM.middleMatrixKernelCoefficientSpan_eq_of_firstColumn_reduction
