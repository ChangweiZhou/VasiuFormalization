import RequestProject.Reuse.IdealNormalCoordinatePreimage
import RequestProject.Reuse.BasisIdealMultipleCoordinates
import Mathlib.LinearAlgebra.StdBasis

noncomputable section
namespace VasiuICM
universe uA uL uT uP
variable (A : Type uA) [CommRing A] (I : Ideal A)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]

/-- The native normal Hodge range is the usual product L × I T. -/
theorem idealNormalInclusion_range_eq_prod :
    LinearMap.range (idealNormalInclusion A I l t) =
      (⊤ : Submodule A (l → A)).prod (I • (⊤ : Submodule A (t → A))) := by
  classical
  ext v
  rw [idealNormalInclusion_mem_iff]
  change (∀ j, v.2 j ∈ I) ↔
    (v.1 ∈ (⊤ : Submodule A (l → A)) ∧ v.2 ∈ I • (⊤ : Submodule A (t → A)))
  simp only [Submodule.mem_top, true_and]
  simpa only [Pi.basisFun_repr] using!
    (basis_mem_ideal_smul_top_iff A (t → A) t (Pi.basisFun A t) I v.2).symm

variable (P : Type uP) [AddCommGroup P] [Module A P]

/-- Read normal coordinates back as a literal original normal-decomposition equality. -/
theorem normalCoordinate_original_decomposition
    (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t)) :
    Q = ((⊤ : Submodule A (l → A)).prod (I • (⊤ : Submodule A (t → A)))).map
      e.toLinearMap := by
  calc
    Q = (Q.comap e.toLinearMap).map e.toLinearMap :=
      (Submodule.map_comap_eq_of_surjective e.surjective Q).symm
    _ = _ := by rw [hc, idealNormalInclusion_range_eq_prod A I l t]

end VasiuICM
