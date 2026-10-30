import RequestProject.Vasiu.ThreeGeneratorAdditiveSpanChange
import RequestProject.Vasiu.WeightedMatrixTwoThreeGeneratorImage

/-! Scalar-padded kernel coefficients retain both coordinate generators.
Changing natural representatives is proved to preserve their whole span. -/
namespace VasiuICM

def scalarPaddedCoefficientSpan (m e d s : ℕ) (a b : ℤ) :
    AddSubgroup (ZMod m × ZMod m) :=
  AddSubgroup.closure {((s:ZMod m)*d,0),(0,(s:ZMod m)*e*d),
    ((s:ZMod m)*a,(s:ZMod m)*e*b)}

theorem scalarPaddedCoefficientSpan_extra_first_mem (m e d s : ℕ) (a b : ℤ) :
    ((s:ZMod m)*e*d,0) ∈ scalarPaddedCoefficientSpan m e d s a b := by
  have hh : ((s:ZMod m)*d,0) ∈ scalarPaddedCoefficientSpan m e d s a b :=
    AddSubgroup.subset_closure (by simp [scalarPaddedCoefficientSpan])
  have he := (scalarPaddedCoefficientSpan m e d s a b).nsmul_mem hh e
  have hv : e • ((s:ZMod m)*d,(0:ZMod m)) = ((s:ZMod m)*e*d,0) := by
    ext <;> simp [nsmul_eq_mul] <;> ring
  rwa [hv] at he

theorem scalarPaddedCoefficientSpan_lift_independent (m e d s : ℕ) (a b a' b' : ℤ)
    (ha : (a:ZMod d)=(a':ZMod d)) (hb : (b:ZMod d)=(b':ZMod d)) :
    scalarPaddedCoefficientSpan m e d s a b = scalarPaddedCoefficientSpan m e d s a' b' := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a a' d).mp ha
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b b' d).mp hb
  have ha' : a'=a+(d:ℤ)*k := (sub_eq_iff_eq_add.mp hk).trans (add_comm _ _)
  have hb' : b'=b+(d:ℤ)*l := (sub_eq_iff_eq_add.mp hl).trans (add_comm _ _)
  apply threeGeneratorAdditiveSpan_eq_of_shift _ _ _ _ k l
  ext <;> simp [ha',hb',zsmul_eq_mul] <;> ring

theorem scalarPaddedCoefficientSpan_full_matrix (m e d s : ℕ) [NeZero m]
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :
    scalarPaddedCoefficientSpan m e d s (A.val 0 0).val (A.val 1 0).val =
      (DrinfeldMatrixIndex.pairAddHom (weightedMatrixTwo e d s A.val)).range := by
  rw [← weightedMatrixThreeGeneratorSpan_eq_range]
  simp only [scalarPaddedCoefficientSpan,weightedMatrixThreeGeneratorSpan,
    Int.cast_natCast,ZMod.natCast_zmod_val]

end VasiuICM
#print axioms VasiuICM.scalarPaddedCoefficientSpan_lift_independent
#print axioms VasiuICM.scalarPaddedCoefficientSpan_full_matrix
