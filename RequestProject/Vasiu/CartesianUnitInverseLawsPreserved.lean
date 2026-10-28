import RequestProject.Vasiu.CartesianUnitInverseWords

/-! The already proved four unit/inverse laws survive a further actual
Cartesian base change for the canonically pulled-back SAME operations. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X X' S S' : Scheme.{u}}
  {p : X ⟶ S} {p' : X' ⟶ S'} {q : X' ⟶ X} {b : S' ⟶ S}
  (H : IsPullback q p' p b)
  (one : S ⟶ X) (inv : X ⟶ X) (mul : pullback p p ⟶ X)
  (h1 : one ≫ p = 𝟙 _) (hi : inv ≫ p = p)
  (hm : mul ≫ p = pullback.fst p p ≫ p)

theorem cartesian_unitInverse_laws_preserved
    (hlaw : ∀ r, unitInverseWord p one inv h1 hi mul r = unitInverseWordTarget p one r) :
    ∀ r, unitInverseWord p'
      (cartesianOperationOne H one h1) (cartesianOperationInv H inv hi)
      (cartesianOperationOne_snd H one h1) (cartesianOperationInv_snd H inv hi)
      (cartesianOperationMul H mul hm) r =
      unitInverseWordTarget p' (cartesianOperationOne H one h1) r := by
  intro r
  apply H.hom_ext
  · rw [cartesian_unitInverseWord_naturality,cartesian_unitInverseWordTarget_naturality,hlaw r]
  · rw [unitInverseWord_over _ _ _ _ _ _ (cartesianOperationMul_snd H mul hm),
      unitInverseWordTarget_over _ _ (cartesianOperationOne_snd H one h1)]

end VasiuICM
#print axioms VasiuICM.cartesian_unitInverse_laws_preserved
