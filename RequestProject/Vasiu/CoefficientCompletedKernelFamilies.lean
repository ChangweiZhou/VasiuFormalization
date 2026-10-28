import RequestProject.Vasiu.CoefficientCompletionSuccessorFamilies

/-! Compatible finite-level degree-zero cocycles are exactly elements of the
kernel of the native completed differential. This only constructs compatible
families; it does not compare completion with cohomology. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (a : Ideal R)
variable (C : CochainComplex (ModuleCat.{u} R) ℕ)

theorem coefficientCompleted_d_eval (n : ℕ)
    (y : (coefficientCompletedUnderlyingCochainComplex R a C).X 0) :
    (((coefficientCompletedUnderlyingCochainComplex R a C).d 0 1).hom y).val n =
      ((coefficientAdicCochainQuotient R a C n).d 0 1).hom (y.val n) := by
  have hc := (coefficientCompletedCochainEvaluation R a C n).comm 0 1
  have hy := ConcreteCategory.congr_hom hc y
  change ((coefficientAdicCochainQuotient R a C n).d 0 1).hom (y.val n) =
    (((coefficientCompletedUnderlyingCochainComplex R a C).d 0 1).hom y).val n at hy
  exact hy.symm

theorem existsUnique_coefficientCompletedKernel_of_successorFamily
    (x : ∀ n : ℕ, LinearMap.ker ((coefficientAdicCochainQuotient R a C (n+1)).d 0 1).hom)
    (h : ∀ {m n : ℕ} (hmn : m ≤ n),
      Submodule.factorPow a (C.X 0) (Nat.add_le_add_right hmn 1) (x n).val = (x m).val) :
    ∃! y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a C).d 0 1).hom,
      ∀ n : ℕ, y.val.val (n+1) = (x n).val := by
  let y : AdicCompletion a (C.X 0) :=
    coefficientCompletionOfSuccessorFamily R a (C.X 0) (fun n => (x n).val) h
  have hy : ∀ n : ℕ, y.val (n+1) = (x n).val :=
    coefficientCompletionOfSuccessorFamily_val R a (C.X 0) (fun n => (x n).val) h
  have hz : ((coefficientCompletedUnderlyingCochainComplex R a C).d 0 1).hom y = 0 := by
    apply coefficientCompletion_ext_successor R a (C.X 1)
    intro n
    rw [coefficientCompleted_d_eval,hy]
    exact (x n).property
  refine ⟨⟨y,hz⟩,hy,?_⟩
  intro z hz'
  apply Subtype.ext
  apply coefficientCompletion_ext_successor R a (C.X 0)
  intro n
  exact (hz' n).trans (hy n).symm

end VasiuICM
#print axioms VasiuICM.coefficientCompleted_d_eval
#print axioms VasiuICM.existsUnique_coefficientCompletedKernel_of_successorFamily
