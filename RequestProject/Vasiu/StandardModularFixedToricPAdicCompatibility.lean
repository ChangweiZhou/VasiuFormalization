import RequestProject.Vasiu.StandardModularFixedPAdicCompatibility

/-!
# Fixed toric p-adic level compatibility

The integral second projection from the fixed `(GL_2 x G_m)/Z_(p)` model to
the fixed `G_m/Z_(p)` model commutes with the rational second projection after
generic-fibre identification.  The fixed-model point-map theorem then carries
the target integral p-adic level into the multiplicative integral level.
-/

namespace VasiuICM

noncomputable local instance fixedToricIntegralGL2Hopf
    (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

noncomputable local instance fixedToricRationalGL2Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

/-- The fixed multiplicative level `G_m(Z_p) <= G_m(Q_p)`. -/
noncomputable def fixedMultiplicativePAdicLevel
    (p : ℕ) (hp : p.Prime) :
    PAdicLevel p hp (AffineGroupHopf.multiplicativeGroup ℚ) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨(FixedStandardIntegralModelAtP.multiplicative p hp).padicIntegralLevel p⟩

/-- The integral second projection from the fixed target model. -/
noncomputable def fixedTargetIntegralToTorus
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p hp).model
      (FixedStandardIntegralModelAtP.multiplicative p hp).model :=
  AffineGroupHopf.directProductSnd _ _

/-- The integral second projection specializes to the represented rational
projection onto `G_m`. -/
theorem fixedTargetIntegralToTorus_genericFibre
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom.comp
        (FixedStandardIntegralModelAtP.multiplicative p hp).genericFibreComparison
        ((fixedTargetIntegralToTorus p hp).baseChange ℚ) =
      AffineGroupHopf.Hom.comp ModularCurveToricTarget.toTorus
        (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p hp).genericFibreComparison := by
  apply AffineGroupHopf.Hom.ext
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      simpa only [map_add] using! congrArg₂ (fun a b => a + b) hx hy
  | C_mul_T n c =>
      simp only [map_mul]
      congr 1
      · rw [LaurentPolynomial.C_eq_algebraMap]
        exact (AlgHomClass.commutes
          (AffineGroupHopf.Hom.comp
            (FixedStandardIntegralModelAtP.multiplicative
              p hp).genericFibreComparison
            ((fixedTargetIntegralToTorus p hp).baseChange ℚ)) c).trans
          (AlgHomClass.commutes
            (AffineGroupHopf.Hom.comp ModularCurveToricTarget.toTorus
              (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
                p hp).genericFibreComparison) c).symm
      · change
          ((fixedTargetIntegralToTorus p hp).baseChange ℚ)
              ((multiplicativeGroupBaseChangeEquiv
                (IntLocalizedAt p hp) ℚ).symm
                  (LaurentPolynomial.T n)) =
            (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
              p hp).genericFibreEquiv.symm
              ((AffineGroupHopf.directProductSnd
                ModularCurveShimura.rationalGroup
                (AffineGroupHopf.multiplicativeGroup ℚ))
                  (LaurentPolynomial.T n))
        have hT :
            (multiplicativeGroupBaseChangeEquiv
              (IntLocalizedAt p hp) ℚ).symm
                (LaurentPolynomial.T n) =
              (1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
                (LaurentPolynomial.T n :
                  LaurentPolynomial (IntLocalizedAt p hp)) := by
          apply (multiplicativeGroupBaseChangeEquiv
            (IntLocalizedAt p hp) ℚ).injective
          change
            (multiplicativeGroupBaseChangeEquiv
                (IntLocalizedAt p hp) ℚ)
              ((multiplicativeGroupBaseChangeEquiv
                (IntLocalizedAt p hp) ℚ).symm
                  (LaurentPolynomial.T n)) =
            (multiplicativeGroupBaseChangeEquiv
                (IntLocalizedAt p hp) ℚ)
              ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
                (LaurentPolynomial.T n :
                  LaurentPolynomial (IntLocalizedAt p hp)))
          rw [BialgEquiv.apply_symm_apply]
          exact (laurentBaseChangeBialgEquiv_one_tmul_T
            (IntLocalizedAt p hp) ℚ n).symm
        rw [hT, AffineGroupHopf.Hom.baseChange_tmul]
        change
          (1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
              (AffineGroupHopf.directProductSnd
                (GeneralLinearCoordinate.affineGroup
                  (Fin 2) (IntLocalizedAt p hp))
                (AffineGroupHopf.multiplicativeGroup
                  (IntLocalizedAt p hp)))
                (LaurentPolynomial.T n) = _
        rw [AffineGroupHopf.directProductSnd_apply]
        apply (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p hp).genericFibreEquiv.injective
        rw [AffineGroupHopf.directProductSnd_apply]
        change
          (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
              p hp).genericFibreEquiv
            ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
              ((1 : GeneralLinearCoordinate.Coordinate
                  (Fin 2) (IntLocalizedAt p hp)) ⊗ₜ[
                    IntLocalizedAt p hp]
                (LaurentPolynomial.T n :
                  LaurentPolynomial (IntLocalizedAt p hp)))) =
          (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
              p hp).genericFibreEquiv
            ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
              p hp).genericFibreEquiv.symm
                ((1 : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) ⊗ₜ[ℚ]
                  (LaurentPolynomial.T n : LaurentPolynomial ℚ)))
        rw [(FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p hp).genericFibreEquiv.apply_symm_apply]
        change
          tensorBialgEquivCongr
              (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
                (Fin 2) (IntLocalizedAt p hp) ℚ)
              (multiplicativeGroupBaseChangeEquiv
                (IntLocalizedAt p hp) ℚ)
            (tensorBaseChangeBialgEquiv (IntLocalizedAt p hp) ℚ
              (GeneralLinearCoordinate.Coordinate
                (Fin 2) (IntLocalizedAt p hp))
              (LaurentPolynomial (IntLocalizedAt p hp))
                ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
                  ((1 : GeneralLinearCoordinate.Coordinate
                      (Fin 2) (IntLocalizedAt p hp)) ⊗ₜ[
                        IntLocalizedAt p hp]
                    (LaurentPolynomial.T n :
                      LaurentPolynomial (IntLocalizedAt p hp))))) =
            (1 : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) ⊗ₜ[ℚ]
              (LaurentPolynomial.T n : LaurentPolynomial ℚ)
        rw [tensorBaseChangeBialgEquiv_tmul, tensorBialgEquivCongr_tmul]
        rw [← Algebra.TensorProduct.one_def]
        rw [map_one]
        exact congrArg
          (fun b : LaurentPolynomial ℚ =>
            (1 : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) ⊗ₜ[ℚ] b)
          (laurentBaseChangeBialgEquiv_one_tmul_T
            (IntLocalizedAt p hp) ℚ n)

/-- The fixed target p-adic level maps to the fixed multiplicative level. -/
theorem fixedTargetPAdicLevel_mapsTo_multiplicative
    (p : ℕ) (hp : p.Prime) :
    (fixedTargetPAdicLevel p hp).MapsTo
      (fixedMultiplicativePAdicLevel p hp)
      ModularCurveToricTarget.toTorus := by
  letI : Fact p.Prime := ⟨hp⟩
  exact FixedStandardIntegralModelAtP.map_padicIntegralLevel_le p
    (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp)
    (FixedStandardIntegralModelAtP.multiplicative p hp)
    (fixedTargetIntegralToTorus p hp)
    ModularCurveToricTarget.toTorus
    (fixedTargetIntegralToTorus_genericFibre p hp)

end VasiuICM
