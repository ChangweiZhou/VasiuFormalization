import RequestProject.Vasiu.ProjectiveFormalFreeWeightQuotient
import RequestProject.Vasiu.ProjectiveAdicFinitePiFiltration
import Mathlib.LinearAlgebra.Quotient.Pi

/-! Actual coefficient reduction of the finite ordered-chart product. Only
the chart set is finite; the individual Laurent weight modules need not be. -/
noncomputable section
universe u
namespace VasiuICM

private theorem finitePi_ideal_smul_top_eq
    {R : Type*} [CommRing R] {α : Type*} [Fintype α]
    (M : α → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    (I : Ideal R) :
    I • (⊤ : Submodule R (∀ a, M a)) =
      Submodule.pi Set.univ (fun a => I • (⊤ : Submodule R (M a))) := by
  ext x
  rw [finitePi_mem_ideal_smul_top_iff]
  simp only [Submodule.mem_pi,Set.mem_univ,true_implies]

variable (R : Type u) [CommRing R] (N m : ℕ) (n : ℤ) (I : Ideal R)

def orderedLaurentWeightCoefficientQuotientEquiv :
    (OrderedLaurentWeightTerm R N m n ⧸
      (I • (⊤ : Submodule R (OrderedLaurentWeightTerm R N m n)))) ≃ₗ[R]
        OrderedLaurentWeightTerm (R ⧸ I) N m n := by
  classical
  let M : OrderedLaurentIndex N m → Type u := fun S =>
    ↥(partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n)
  have h : I • (⊤ : Submodule R (∀ S, M S)) =
      Submodule.pi Set.univ (fun S => I • (⊤ : Submodule R (M S))) :=
    finitePi_ideal_smul_top_eq (R := R) (α := OrderedLaurentIndex N m) (M := M) I
  exact (Submodule.quotEquivOfEq _ _ h).trans
    ((Submodule.quotientPi (fun S => I • (⊤ : Submodule R (M S)))).trans
      (LinearEquiv.piCongrRight fun S =>
        partialLaurentWeightCoefficientQuotientEquiv N (orderedLaurentCoordinateSet S) R n I))

theorem orderedLaurentWeightCoefficientQuotientEquiv_mk
    (s : OrderedLaurentWeightTerm R N m n) :
    orderedLaurentWeightCoefficientQuotientEquiv R N m n I (Submodule.Quotient.mk s) =
      orderedLaurentWeightCoefficientMap (Ideal.Quotient.mk I) m n s := by
  funext S
  change partialLaurentWeightCoefficientQuotientEquiv N (orderedLaurentCoordinateSet S) R n I
    (Submodule.Quotient.mk (s S)) = _
  exact partialLaurentWeightCoefficientQuotientEquiv_mk N (orderedLaurentCoordinateSet S) R n I (s S)

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightCoefficientQuotientEquiv
#print axioms VasiuICM.orderedLaurentWeightCoefficientQuotientEquiv_mk
