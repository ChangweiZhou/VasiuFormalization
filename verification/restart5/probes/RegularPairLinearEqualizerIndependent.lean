import RequestProject.Reuse.RegularPairLinearEqualizer

noncomputable section
namespace VasiuICM

/-- Scalar uniqueness makes the coordinatewise lift genuinely linear. -/
example
    {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    (x y : A) (hx : IsSMulRegular A x)
    (hy : IsSMulRegular (QuotSMulTop x A) y) (n : ℕ)
    (f : P →ₗ[A] (Fin n → Localization.Away x))
    (g : P →ₗ[A] (Fin n → Localization.Away y))
    (hc : ∀ z j,
      IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y (f z j) =
      IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x*y)) y x (g z j)) :
    ∃ h : P →ₗ[A] (Fin n → A), ∀ z j,
      algebraMap A (Localization.Away x) (h z j) = f z j ∧
      algebraMap A (Localization.Away y) (h z j) = g z j := regularPair_linear_equalizer x y hx hy n f g hc
end VasiuICM
#print axioms VasiuICM.regularPair_linear_equalizer
