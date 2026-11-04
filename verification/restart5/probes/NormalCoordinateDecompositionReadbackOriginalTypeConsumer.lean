import RequestProject.Reuse.NormalCoordinateDecompositionReadback
noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A)
  (l t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]

example : LinearMap.range (idealNormalInclusion A I l t) =
    (⊤ : Submodule A (l → A)).prod (I • (⊤ : Submodule A (t → A))) := by
  exact idealNormalInclusion_range_eq_prod A I l t

example (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t)) :
    Q = ((⊤ : Submodule A (l → A)).prod (I • (⊤ : Submodule A (t → A)))).map
      e.toLinearMap := by
  exact normalCoordinate_original_decomposition A I l t P Q e hc
end VasiuICM
