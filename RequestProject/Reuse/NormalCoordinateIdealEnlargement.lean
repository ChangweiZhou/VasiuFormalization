import RequestProject.Reuse.IdealModuleProductEquiv
import RequestProject.Reuse.IdealNormalIdealEnlargement

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (H I : Ideal A) (hHI : H ≤ I) (l t : Type*) [Fintype t]
    (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A H l t))
include hHI hQ

theorem normalCoordinateIdealEnlargement_preimage :
    (Q ⊔ idealModuleProduct A P I).comap e.toLinearMap =
      LinearMap.range (idealNormalInclusion A I l t) := by
  have hh : (LinearMap.range (idealNormalInclusion A H l t)).map e.toLinearMap = Q := by
    rw [← hQ]
    exact Submodule.map_comap_eq_of_surjective e.surjective Q
  have hi := congrArg (fun N : Submodule A ((l → A) × (t → A)) => N.map e.toLinearMap)
    (idealNormalIdealEnlargement_sup A H I hHI l t)
  change (LinearMap.range (idealNormalInclusion A H l t) ⊔ idealModuleProduct A ((l → A) × (t → A)) I).map e.toLinearMap = _ at hi
  rw [Submodule.map_sup,hh,idealModuleProduct_equiv_map] at hi
  rw [hi]
  exact Submodule.comap_map_eq_of_injective e.injective _
end VasiuICM
