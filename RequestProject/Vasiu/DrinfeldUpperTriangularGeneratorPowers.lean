import RequestProject.Vasiu.GeneralLinearTwoUpperTriangularInverse
import RequestProject.Vasiu.DrinfeldMatrixSectionComposition

/-! Actual column reindexing by an upper-triangular residual GL₂ matrix
mutually generates the original first cyclic subgroup. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)

theorem matrixFirstSection_overHom_of_lowerLeft_zero
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) (hA : A 1 0 = 0) :
    schemeHomOverToOverHom (G.matrixFirstSection t P Q A) =
      (schemeHomOverToOverHom P) ^ (A 0 0).val := by
  have h := G.toAnthropicRelativeGroupLaw_linComb t P Q (A 0 0).val (A 1 0).val
  change schemeHomOverToOverHom
    (G.toAnthropicRelativeGroupLaw.linCombOver t P Q (A 0 0).val (A 1 0).val) = _
  exact h.trans (by rw [hA, ZMod.val_zero, pow_zero, mul_one])

theorem upperTriangular_matrix_generator_powers
    (hn : 2 ≤ n)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n))
    (hA : A.val 1 0 = 0) :
    schemeHomOverToOverHom P =
      (schemeHomOverToOverHom (G.matrixFirstSection t P Q A.val)) ^ (A.inv 0 0).val ∧
    schemeHomOverToOverHom (G.matrixFirstSection t P Q A.val) =
      (schemeHomOverToOverHom P) ^ (A.val 0 0).val := by
  refine ⟨?_, G.matrixFirstSection_overHom_of_lowerLeft_zero t P Q A.val hA⟩
  have hcomp := G.matrixFirstSection_comp t P Q hP hQ A.val A.inv
  rw [A.val_inv, G.matrixFirstSection_one t P Q hn] at hcomp
  have h := G.matrixFirstSection_overHom_of_lowerLeft_zero t
    (G.matrixFirstSection t P Q A.val) (G.matrixSecondSection t P Q A.val)
    A.inv (DrinfeldMatrixIndex.inverse_lowerLeft_eq_zero A hA)
  exact (congrArg schemeHomOverToOverHom hcomp).symm.trans h

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.upperTriangular_matrix_generator_powers
