import RequestProject.Vasiu.ProjectiveFormalFreeTopFiniteLevel
import RequestProject.Vasiu.CoefficientCompletionSuccessorFamilies

/-! Completion of the original positive-top homology is the compatible
family of actual reduced-native top homologies, with canonical coordinates.
This is NOT homology of the completed complex. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R) (q : ℕ) (n : ℤ)

def orderedLaurentPositiveTopReducedFamilies : Submodule R
    (∀ k : ℕ, (orderedLaurentWeightReducedCochainComplex R (q+2) n I (k+1)).homology (q+1)) where
  carrier := {x | ∀ {j k : ℕ} (hjk : j ≤ k),
    HomologicalComplex.homologyMap
      (orderedLaurentNativeReducedTransition R I (q+2) n (Nat.add_le_add_right hjk 1)) (q+1)
      (x k) = x j}
  zero_mem' := by intro j k h; exact map_zero _
  add_mem' hx hy := by
    intro j k h
    simp only [Pi.add_apply,map_add,hx h,hy h]
  smul_mem' r x hx := by
    intro j k h
    simp only [Pi.smul_apply,map_smul,hx h]

private theorem orderedLaurentPositiveTopFamilyCompletion_coherence
    (x : orderedLaurentPositiveTopReducedFamilies R I q n) {j k : ℕ} (h : j ≤ k) :
    Submodule.factorPow I
      ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1))
      (Nat.add_le_add_right h 1)
      ((orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1)).symm (x.val k)) =
      (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (j+1)).symm (x.val j) := by
  apply (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (j+1)).injective
  rw [← orderedLaurentPositiveTopHomologyCoefficientEquiv_transition]
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact x.property h

def orderedLaurentPositiveTopFamilyCompletion
    (x : orderedLaurentPositiveTopReducedFamilies R I q n) :
    AdicCompletion I ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) :=
  coefficientCompletionOfSuccessorFamily R I _
    (fun k => (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1)).symm (x.val k))
    (orderedLaurentPositiveTopFamilyCompletion_coherence R I q n x)

@[simp] theorem orderedLaurentPositiveTopFamilyCompletion_val
    (x : orderedLaurentPositiveTopReducedFamilies R I q n) (k : ℕ) :
    (orderedLaurentPositiveTopFamilyCompletion R I q n x).val (k+1) =
      (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1)).symm (x.val k) :=
  coefficientCompletionOfSuccessorFamily_val R I _ _
    (orderedLaurentPositiveTopFamilyCompletion_coherence R I q n x) k

def orderedLaurentPositiveTopCompletionTowerEquiv :
    AdicCompletion I ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) ≃ₗ[R]
      orderedLaurentPositiveTopReducedFamilies R I q n where
  toFun x := ⟨fun k => orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1)
      (x.val (k+1)), by
    intro j k h
    rw [orderedLaurentPositiveTopHomologyCoefficientEquiv_transition]
    exact congrArg (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (j+1))
      (x.property (Nat.add_le_add_right h 1))⟩
  invFun := orderedLaurentPositiveTopFamilyCompletion R I q n
  left_inv x := by
    apply coefficientCompletion_ext_successor R I _
    intro k
    rw [orderedLaurentPositiveTopFamilyCompletion_val]
    exact LinearEquiv.symm_apply_apply _ _
  right_inv x := by
    apply Subtype.ext
    funext k
    change orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1)
      ((orderedLaurentPositiveTopFamilyCompletion R I q n x).val (k+1)) = x.val k
    rw [orderedLaurentPositiveTopFamilyCompletion_val,LinearEquiv.apply_symm_apply]
  map_add' x y := by
    apply Subtype.ext
    funext k
    exact map_add (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1)) _ _
  map_smul' r x := by
    apply Subtype.ext
    funext k
    exact map_smul (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1)) r _

@[simp] theorem orderedLaurentPositiveTopCompletionTowerEquiv_apply
    (x : AdicCompletion I ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)))
    (k : ℕ) :
    (orderedLaurentPositiveTopCompletionTowerEquiv R I q n x).val k =
      orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n (k+1) (x.val (k+1)) := rfl

theorem orderedLaurentPositiveTopCompletionTowerEquiv_of
    (x : (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) (k : ℕ) :
    (orderedLaurentPositiveTopCompletionTowerEquiv R I q n (AdicCompletion.of I _ x)).val k =
      orderedLaurentNativeHomologyReduction R I (q+2) n (k+1) (q+1) x := by
  rw [orderedLaurentPositiveTopCompletionTowerEquiv_apply]
  exact orderedLaurentPositiveTopHomologyCoefficientEquiv_mk R I q n (k+1) x

end VasiuICM
#print axioms VasiuICM.orderedLaurentPositiveTopCompletionTowerEquiv
#print axioms VasiuICM.orderedLaurentPositiveTopCompletionTowerEquiv_of
