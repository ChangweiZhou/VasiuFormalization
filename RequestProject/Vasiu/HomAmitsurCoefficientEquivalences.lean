import RequestProject.Vasiu.FlatHomBaseChangeFinitePresentation
import RequestProject.Vasiu.AmitsurCoefficientDifferentials

/-! Literal Hom-valued coefficient identifications in the first three Amitsur
degrees. Finite presentation and flat base change replace any projectivity assumption. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FlatHomBaseChange
universe u
variable (R S P M : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable [Module.Flat R S] [Module.FinitePresentation R P]

def homDegreeZeroEquiv : S ⊗[R] (P →ₗ[R] M) ≃ₗ[R] (P →ₗ[R] S ⊗[R] M) :=
  (homTensorEquiv R S P M).restrictScalars R

def homDegreeOneEquiv : S ⊗[R] (S ⊗[R] (P →ₗ[R] M)) ≃ₗ[R]
    (P →ₗ[R] S ⊗[R] (S ⊗[R] M)) :=
  ((homDegreeZeroEquiv R S P M).lTensor S).trans
    ((homTensorEquiv R S P (S ⊗[R] M)).restrictScalars R)

def homDegreeTwoEquiv : S ⊗[R] (S ⊗[R] (S ⊗[R] (P →ₗ[R] M))) ≃ₗ[R]
    (P →ₗ[R] S ⊗[R] (S ⊗[R] (S ⊗[R] M))) :=
  ((homDegreeOneEquiv R S P M).lTensor S).trans
    ((homTensorEquiv R S P (S ⊗[R] (S ⊗[R] M))).restrictScalars R)

@[simp] theorem homDegreeZeroEquiv_tmul (s : S) (f : P →ₗ[R] M) (x : P) :
    homDegreeZeroEquiv R S P M (s ⊗ₜ[R] f) x = s ⊗ₜ[R] f x :=
  homTensorEquiv_tmul R S P M s f x

@[simp] theorem homDegreeOneEquiv_tmul (s t : S) (f : P →ₗ[R] M) (x : P) :
    homDegreeOneEquiv R S P M (s ⊗ₜ[R] (t ⊗ₜ[R] f)) x =
      s ⊗ₜ[R] (t ⊗ₜ[R] f x) := by
  change homTensorEquiv R S P (S ⊗[R] M)
    (s ⊗ₜ[R] homDegreeZeroEquiv R S P M (t ⊗ₜ[R] f)) x = _
  rw [homTensorEquiv_tmul,homDegreeZeroEquiv_tmul]

@[simp] theorem homDegreeTwoEquiv_tmul (s t u : S) (f : P →ₗ[R] M) (x : P) :
    homDegreeTwoEquiv R S P M (s ⊗ₜ[R] (t ⊗ₜ[R] (u ⊗ₜ[R] f))) x =
      s ⊗ₜ[R] (t ⊗ₜ[R] (u ⊗ₜ[R] f x)) := by
  change homTensorEquiv R S P (S ⊗[R] (S ⊗[R] M))
    (s ⊗ₜ[R] homDegreeOneEquiv R S P M (t ⊗ₜ[R] (u ⊗ₜ[R] f))) x = _
  rw [homTensorEquiv_tmul,homDegreeOneEquiv_tmul]

end VasiuICM.FlatHomBaseChange
#print axioms VasiuICM.FlatHomBaseChange.homDegreeOneEquiv_tmul
#print axioms VasiuICM.FlatHomBaseChange.homDegreeTwoEquiv_tmul
