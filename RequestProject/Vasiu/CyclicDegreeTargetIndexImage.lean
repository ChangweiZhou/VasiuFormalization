import RequestProject.Vasiu.CyclicDegreeTargetDifferenceIndex

/-! Kernel-coset equality of actual source indices gives equality of their
images under the native group morphism, not a new supplied image relation. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 theorem cyclicDegreeKernelIndex_image_one
    (d N : ℕ) [NeZero d] [NeZero N] (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hA : (schemeHomOverToOverHom A)^(d*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(d*N) = 1)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1)
    (c : ZMod (d*N)) :
    G.drinfeldIndexHom (𝟙 S) A B hA hB
      (Multiplicative.ofAdd ((N : ZMod (d*N))*c, 0)) ≫ φ = 1 := by
  have hc : (N : ZMod (d*N))*c = ((N*c.val : ℕ) : ZMod (d*N)) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hc]
  change ((schemeHomOverToOverHom A)^(((N*c.val : ℕ) : ZMod (d*N)).val) *
    (schemeHomOverToOverHom B)^(0 : ZMod (d*N)).val) ≫ φ = 1
  simp only [ZMod.val_zero, pow_zero, mul_one, ZMod.val_natCast]
  rw [← pow_eq_pow_mod _ hA, pow_mul, MonObj.pow_comp, hker, one_pow]

 theorem cyclicDegreeTargetIndex_image_eq
    (d N : ℕ) [NeZero d] [NeZero N] (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hA : (schemeHomOverToOverHom A)^(d*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(d*N) = 1)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1)
    (v : ZMod (d*N) × ZMod (d*N)) (z : ZMod N × ZMod N) (c : ZMod (d*N))
    (hc : v - DrinfeldIndex.cyclicDegreeUpperIndex d N z = ((N:ZMod (d*N))*c,0)) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv v) ≫ φ.left =
      (G.cyclicDegreeTargetSourceSection d N A B z).val ≫ φ.left := by
  let F := G.drinfeldIndexHom (𝟙 S) A B hA hB
  have hh := congrArg (fun w => F (Multiplicative.ofAdd w)) hc
  simp only [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv] at hh
  have hi := congrArg (fun q : Over.mk (𝟙 S) ⟶ G.overObj => q ≫ φ) hh
  simp only [MonObj.mul_comp, GrpObj.inv_comp] at hi
  change (F (Multiplicative.ofAdd v) ≫ φ) *
    (F (Multiplicative.ofAdd (DrinfeldIndex.cyclicDegreeUpperIndex d N z)) ≫ φ)⁻¹ = _ at hi
  rw [G.cyclicDegreeKernelIndex_image_one H d N φ A B hA hB hker c] at hi
  have he := congrArg (fun q : Over.mk (𝟙 S) ⟶ H.overObj => q.left)
    (mul_inv_eq_one.mp hi)
  change (F (Multiplicative.ofAdd v)).left ≫ φ.left =
    (F (Multiplicative.ofAdd (DrinfeldIndex.cyclicDegreeUpperIndex d N z))).left ≫ φ.left at he
  dsimp only [F] at he
  rw [G.drinfeldIndexHom_left, ← G.cyclicDegreeTargetSourceSection_indexHom d N A B hA hB] at he
  exact he

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeKernelIndex_image_one
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetIndex_image_eq
