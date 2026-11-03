import RequestProject.Reuse.RegularPairAwayEqualizer

noncomputable section
namespace VasiuICM

/-- Scalar uniqueness makes the coordinatewise lift genuinely linear. -/
theorem regularPair_linear_equalizer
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
      algebraMap A (Localization.Away y) (h z j) = g z j := by
  classical
  have he (z : P) (j : Fin n) := regularPair_away_equalizer x y hx hy (f z j) (g z j) (hc z j)
  choose r hr hu using he
  let h : P →ₗ[A] (Fin n → A) := {
    toFun := r
    map_add' := by
      intro z w
      funext j
      apply (hu (z+w) j (r z j + r w j) ?_).symm
      constructor
      · simp only [map_add, (hr z j).1, (hr w j).1, Pi.add_apply]
      · simp only [map_add, (hr z j).2, (hr w j).2, Pi.add_apply]
    map_smul' := by
      intro a z
      funext j
      apply (hu (a • z) j (a * r z j) ?_).symm
      constructor
      · simp only [map_mul, (hr z j).1, map_smul, Pi.smul_apply, Algebra.smul_def]
      · simp only [map_mul, (hr z j).2, map_smul, Pi.smul_apply, Algebra.smul_def] }
  exact ⟨h, hr⟩

end VasiuICM
#print axioms VasiuICM.regularPair_linear_equalizer
