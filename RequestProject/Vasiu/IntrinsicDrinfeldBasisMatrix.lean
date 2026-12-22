import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic
import RequestProject.Vasiu.IntrinsicThreeBasisSwap

/-! An actual GL2(Z/n)-matrix permutes the ORIGINAL full graph-product
labels. Its column-combination sections therefore retain the full intrinsic
basis predicate; no change-of-basis hypothesis is supplied. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem basisDivisorOver_matrix {n : ℕ} [NeZero n] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n=1)
    (hQ : (schemeHomOverToOverHom Q)^n=1)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :
    G.basisDivisorOver n t (G.matrixFirstSection t P Q A.val)
      (G.matrixSecondSection t P Q A.val) = G.basisDivisorOver n t P Q := by
  let σ : Equiv.Perm (Fin (n*n)) :=
    (DrinfeldIndex.pairEquiv (n := n)).symm.trans
      ((DrinfeldMatrixIndex.pairEquiv A).trans DrinfeldIndex.pairEquiv)
  have hσ (z : ZMod n × ZMod n) :
      σ (DrinfeldIndex.pairEquiv z) =
        DrinfeldIndex.pairEquiv (DrinfeldMatrixIndex.pairMap A.val z) := by
    simp only [σ,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  apply prodKerGraph_eq_of_reindex G.hom _ _ _ _ σ
  intro i
  let z := (DrinfeldIndex.pairEquiv (n := n)).symm i
  have hz : DrinfeldIndex.pairEquiv z = i :=
    (DrinfeldIndex.pairEquiv (n := n)).apply_symm_apply i
  rw [← hz,hσ]
  simp only [RelativeGroupLaw.basisTupleOver,
    DrinfeldIndex.pairEquiv_val_div,DrinfeldIndex.pairEquiv_val_mod]
  exact congrArg Subtype.val (G.linComb_matrix_mod t P Q hP hQ A.val z)

theorem IsDrinfeldBasisOver.matrix [IsSeparated G.hom] {n : ℕ} [NeZero n]
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {P Q : SchemeHomOver t G.hom} (hb : G.IsDrinfeldBasisOver n t P Q)
    (hn : 2 ≤ n) (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :
    G.IsDrinfeldBasisOver n t (G.matrixFirstSection t P Q A.val)
      (G.matrixSecondSection t P Q A.val) := by
  have ht := hb.generators_pow_eq_one G t hn
  rw [G.isDrinfeldBasisOver_iff,
    G.basisDivisorOver_matrix t P Q ht.1 ht.2 A]
  exact (G.isDrinfeldBasisOver_iff n t P Q).mp hb

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.basisDivisorOver_matrix
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.matrix
