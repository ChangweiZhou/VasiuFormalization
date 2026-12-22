import RequestProject.Vasiu.NativeGeometricDrinfeldBasisLift

/-! An existing actual three-basis lifts to every positive three-power level
on the same geometric-field elliptic curve, with the prescribed lower basis.
Each step uses actual finite étale surjective multiplication and the original
graph-divisor full-basis proof. No infinite coherence or rank hypothesis. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] [IsAlgClosed K]

 theorem nativeGeometric_exists_prescribed_threePower_basis
    (W : WeierstrassCurve K) [W.IsElliptic] (h3 : IsUnit (3 : K))
    (P Q : SchemeHomOver (𝟙 (Spec (.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (r : ℕ) :
    ∃ A B : SchemeHomOver (𝟙 (Spec (.of K))) (projectiveCommGroupScheme W).hom,
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3^(r+1)) (𝟙 _) A B ∧
      (schemeHomOverToOverHom A)^(3^r) = schemeHomOverToOverHom P ∧
      (schemeHomOverToOverHom B)^(3^r) = schemeHomOverToOverHom Q := by
  induction r with
  | zero => exact ⟨P,Q,by simpa using! hb,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨U,V,hu,hU,hV⟩ := ih
    have hn : 2 ≤ 3^(r+1) := by
      have hp : 0 < (3:ℕ)^r := pow_pos (by norm_num) _
      rw [pow_succ]
      omega
    have hd : 3 ∣ 3^(r+1) := ⟨3^r,by rw [pow_succ]; ac_rfl⟩
    have hunit : IsUnit ((3^(r+1):ℕ):K) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using! h3.pow (r+1)
    obtain ⟨A,B,hab,hAU,hBV⟩ :=
      nativeGeometric_exists_drinfeld_triple_lift W (3^(r+1)) hn hd h3 hunit U V hu
    have ha : (schemeHomOverToOverHom A)^3 = schemeHomOverToOverHom U := by
      apply Over.OverMorphism.ext
      rw [(projectiveCommGroupScheme W).section_pow_left]
      exact hAU
    have hb' : (schemeHomOverToOverHom B)^3 = schemeHomOverToOverHom V := by
      apply Over.OverMorphism.ext
      rw [(projectiveCommGroupScheme W).section_pow_left]
      exact hBV
    refine ⟨A,B,?_,?_,?_⟩
    · simpa only [pow_succ, Nat.mul_comm, Nat.succ_eq_add_one] using! hab
    · rw [show (3:ℕ)^(r+1)=3*(3^r) by rw [pow_succ]; ac_rfl, pow_mul, ha]
      exact hU
    · rw [show (3:ℕ)^(r+1)=3*(3^r) by rw [pow_succ]; ac_rfl, pow_mul, hb']
      exact hV

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeGeometric_exists_prescribed_threePower_basis
