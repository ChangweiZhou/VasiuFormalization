import RequestProject.Vasiu.HomAmitsurCoefficientEquivalences

/-! The coefficient equivalences commute with the actual signed insertion maps. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FlatHomBaseChange
open FaithfullyFlatAmitsurCoefficients
universe u
variable (R S P M : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable [Module.Flat R S] [Module.FinitePresentation R P]

theorem homDegreeZero_differential (x : S ⊗[R] (P →ₗ[R] M)) :
    homDegreeOneEquiv R S P M (differentialZero R S (P →ₗ[R] M) x) =
      (differentialZero R S M).comp (homDegreeZeroEquiv R S P M x) := by
  have h : (homDegreeOneEquiv R S P M).toLinearMap.comp
      (differentialZero R S (P →ₗ[R] M)) =
      (LinearMap.compRight R (differentialZero R S M) (M := P)).comp
        (homDegreeZeroEquiv R S P M).toLinearMap := by
    apply TensorProduct.ext'
    intro s f
    apply LinearMap.ext
    intro y
    change homDegreeOneEquiv R S P M
      (differentialZero R S (P →ₗ[R] M) (s ⊗ₜ[R] f)) y =
        differentialZero R S M (homDegreeZeroEquiv R S P M (s ⊗ₜ[R] f) y)
    simp only [differentialZero_tmul,map_sub,LinearMap.sub_apply,
      homDegreeOneEquiv_tmul,homDegreeZeroEquiv_tmul]
  exact LinearMap.congr_fun h x

theorem homDegreeOne_differential (x : S ⊗[R] (S ⊗[R] (P →ₗ[R] M))) :
    homDegreeTwoEquiv R S P M (differentialOne R S (P →ₗ[R] M) x) =
      (differentialOne R S M).comp (homDegreeOneEquiv R S P M x) := by
  have h : (homDegreeTwoEquiv R S P M).toLinearMap.comp
      (differentialOne R S (P →ₗ[R] M)) =
      (LinearMap.compRight R (differentialOne R S M) (M := P)).comp
        (homDegreeOneEquiv R S P M).toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro s
    apply TensorProduct.ext'
    intro t f
    apply LinearMap.ext
    intro y
    change homDegreeTwoEquiv R S P M
      (differentialOne R S (P →ₗ[R] M) (s ⊗ₜ[R] (t ⊗ₜ[R] f))) y =
        differentialOne R S M
          (homDegreeOneEquiv R S P M (s ⊗ₜ[R] (t ⊗ₜ[R] f)) y)
    simp only [differentialOne_tmul,map_add,map_sub,LinearMap.add_apply,
      LinearMap.sub_apply,homDegreeTwoEquiv_tmul,homDegreeOneEquiv_tmul]
  exact LinearMap.congr_fun h x

end VasiuICM.FlatHomBaseChange
#print axioms VasiuICM.FlatHomBaseChange.homDegreeZero_differential
#print axioms VasiuICM.FlatHomBaseChange.homDegreeOne_differential
