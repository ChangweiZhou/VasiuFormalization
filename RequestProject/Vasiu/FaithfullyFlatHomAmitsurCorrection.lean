import RequestProject.Vasiu.HomAmitsurDifferentialNaturality
import RequestProject.Vasiu.FaithfullyFlatAmitsurDegreeOne

/-! A genuine Hom-valued Amitsur correction, without projectivity of the source.
The overlap cocycle is still an explicit actual input, not inferred from local existence. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FlatHomBaseChange
open FaithfullyFlatAmitsurCoefficients
universe u
variable (R S P M : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable [Module.FaithfullyFlat R S] [Module.FinitePresentation R P]

theorem exists_hom_correction (δ : P →ₗ[R] S ⊗[R] (S ⊗[R] M))
    (hδ : (differentialOne R S M).comp δ = 0) :
    ∃ c : P →ₗ[R] S ⊗[R] M, (differentialZero R S M).comp c = δ := by
  let x := (homDegreeOneEquiv R S P M).symm δ
  have hx : differentialOne R S (P →ₗ[R] M) x = 0 := by
    apply (homDegreeTwoEquiv R S P M).injective
    rw [homDegreeOne_differential,map_zero]
    simpa only [x,LinearEquiv.apply_symm_apply] using! hδ
  obtain ⟨y,hy⟩ := exists_correction_of_degreeOne_cocycle R S (P →ₗ[R] M) x hx
  refine ⟨homDegreeZeroEquiv R S P M y,?_⟩
  rw [← homDegreeZero_differential,hy]
  exact (homDegreeOneEquiv R S P M).apply_symm_apply δ

end VasiuICM.FlatHomBaseChange
#print axioms VasiuICM.FlatHomBaseChange.exists_hom_correction
