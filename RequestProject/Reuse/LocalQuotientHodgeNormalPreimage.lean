import RequestProject.Reuse.LocalHodgeNormalPreimage
import Mathlib.RingTheory.Jacobson.Radical

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] [IsLocalRing A] (H : Ideal A)
    (hH : H ≤ Ring.jacobson A) (l t : Type*) [Fintype l] [Fintype t]
include hH

theorem localQuotientHodge_exists_normalPreimage
    (V W : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H))) (hVW : IsCompl V W) :
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((l → A) × (t → A)),
      (V.comap (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t)).comap e.toLinearMap =
        LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s)) := by
  letI : Nontrivial (A ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (ne_of_lt (Ring.jacobson_lt_top A)) hH)
  have hh := localHodgeSummands_exists_normalPreimage A (A ⧸ H) (Ideal.Quotient.mk H)
    Ideal.Quotient.mk_surjective l t V W hVW
  rw [Ideal.mk_ker] at hh
  exact hh
end VasiuICM
