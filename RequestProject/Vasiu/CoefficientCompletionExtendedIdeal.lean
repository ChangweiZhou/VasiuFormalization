import RequestProject.Vasiu.CoefficientExtendedIdealQuotient

/-! The coefficient-module completion and the native ring completion at
the extended ideal have the SAME canonical quotient coordinates. This gives
an explicit equivalence, not an arbitrary ring transport. -/
noncomputable section
universe u
namespace VasiuICM
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
variable (a : Ideal R)

def coefficientCompletionExtendedIdealEquiv :
    AdicCompletion a B ≃ AdicCompletion (a.map (algebraMap R B)) B where
  toFun x := ⟨fun n => coefficientExtendedIdealQuotientEquiv R B a n (x.val n), by
    intro m n h
    rw [← coefficientExtendedIdealQuotientEquiv_transition]
    exact congrArg (coefficientExtendedIdealQuotientEquiv R B a m) (x.property h)⟩
  invFun y := ⟨fun n => (coefficientExtendedIdealQuotientEquiv R B a n).symm (y.val n), by
    intro m n h
    apply (coefficientExtendedIdealQuotientEquiv R B a m).injective
    rw [coefficientExtendedIdealQuotientEquiv_transition,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact y.property h⟩
  left_inv x := by
    apply AdicCompletion.ext
    intro n
    exact (coefficientExtendedIdealQuotientEquiv R B a n).symm_apply_apply (x.val n)
  right_inv y := by
    apply AdicCompletion.ext
    intro n
    exact (coefficientExtendedIdealQuotientEquiv R B a n).apply_symm_apply (y.val n)

@[simp] theorem coefficientCompletionExtendedIdealEquiv_val (x : AdicCompletion a B) (n : ℕ) :
    (coefficientCompletionExtendedIdealEquiv R B a x).val n =
      coefficientExtendedIdealQuotientEquiv R B a n (x.val n) := rfl

@[simp] theorem coefficientCompletionExtendedIdealEquiv_of (b : B) :
    coefficientCompletionExtendedIdealEquiv R B a (AdicCompletion.of a B b) =
      AdicCompletion.of (a.map (algebraMap R B)) B b := by
  apply AdicCompletion.ext
  intro n
  exact coefficientExtendedIdealQuotientEquiv_mk R B a n b

end VasiuICM
#print axioms VasiuICM.coefficientCompletionExtendedIdealEquiv
#print axioms VasiuICM.coefficientCompletionExtendedIdealEquiv_of
