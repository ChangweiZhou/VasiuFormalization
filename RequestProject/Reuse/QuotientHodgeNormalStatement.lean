import RequestProject.Reuse.LocalQuotientHodgeNormalPreimage

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H : Ideal A) (l t : Type*) [Fintype l] [Fintype t]

def QuotientHodgeNormalStatement : Prop :=
  ∀ (V W : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H))), IsCompl V W →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((l → A) × (t → A)),
      (V.comap (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t)).comap e.toLinearMap =
        LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s))

theorem quotientHodgeNormalStatement_readback : QuotientHodgeNormalStatement A H l t ↔
  (∀ (V W : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H))), IsCompl V W →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((l → A) × (t → A)),
      (V.comap (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t)).comap e.toLinearMap =
        LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s))) := Iff.rfl

theorem localQuotientHodgeNormalStatement [IsLocalRing A] (hH : H ≤ Ring.jacobson A) :
    QuotientHodgeNormalStatement A H l t :=
  fun V W hVW => localQuotientHodge_exists_normalPreimage A H hH l t V W hVW
end VasiuICM
