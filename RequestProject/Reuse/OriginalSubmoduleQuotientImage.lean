import RequestProject.Reuse.IdealProductQuotientProjection
import RequestProject.Reuse.NormalCoordinateSubmoduleEquiv

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P] (I : Ideal A)

theorem originalSubmodule_quotientImage_preimage (Q : Submodule A P)
    (hIP : idealModuleProduct A P I ≤ Q) :
    (Q.map (idealProductQuotientProjection A P I)).comap
      (idealProductQuotientProjection A P I) = Q := by
  apply Submodule.comap_map_eq_self
  rw [idealProductQuotientProjection_kernel]
  exact hIP

theorem normalCoordinate_idealModuleProduct_le (l t : Type*)
    (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t)) :
    idealModuleProduct A P I ≤ Q := by
  intro v hv
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha x hx
    exact normalCoordinate_ideal_smul_mem A P I l t Q e hQ ⟨a,ha⟩ x
  · intro x y hx hy
    exact Q.add_mem hx hy
end VasiuICM
