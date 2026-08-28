import RequestProject.Vasiu.StandardModularPAdicLevel
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Concrete.AdelicLevel

/-!
# Fixed modular p-adic level compatibility

The integral first projection from the fixed `(GL_2 x G_m)/Z_(p)` model to
the fixed `GL_2/Z_(p)` model commutes with the rational first projection after
generic-fibre identification.  Fixed-model p-adic functoriality then proves
that the actual target level maps into the actual cover level in `Q_p`-points.

No reductivity predicate is used.
-/

namespace VasiuICM

noncomputable local instance fixedCompatibilityIntegralGL2Hopf
    (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

noncomputable local instance fixedCompatibilityRationalGL2Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

/-- The integral first projection between the two fixed standard models. -/
noncomputable def fixedTargetIntegralToCover
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp).model
      (FixedStandardIntegralModelAtP.generalLinearTwo p hp).model :=
  AffineGroupHopf.directProductFst _ _

/-- The integral first projection specializes to the represented rational
projection `GL_2 x G_m -> GL_2`. -/
theorem fixedTargetIntegralToCover_genericFibre
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom.comp
        (FixedStandardIntegralModelAtP.generalLinearTwo p hp).genericFibreComparison
        ((fixedTargetIntegralToCover p hp).baseChange ℚ) =
      AffineGroupHopf.Hom.comp ModularCurveToricTarget.toCover
        (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p hp).genericFibreComparison := by
  apply AffineGroupHopf.Hom.ext
  intro x
  have h :
      AlgHomClass.toAlgHom (AffineGroupHopf.Hom.comp
          (FixedStandardIntegralModelAtP.generalLinearTwo p hp).genericFibreComparison
          ((fixedTargetIntegralToCover p hp).baseChange ℚ)) =
        AlgHomClass.toAlgHom (AffineGroupHopf.Hom.comp
          ModularCurveToricTarget.toCover
          (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
            p hp).genericFibreComparison) := by
    apply GeneralLinearCoordinate.algHom_ext_entry (Fin 2) ℚ
    intro i j
    have hentry :
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) ℚ).symm
            (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) =
          (1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
            GeneralLinearCoordinate.entry (Fin 2)
              (IntLocalizedAt p hp) i j := by
      apply (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) ℚ).injective
      change
        GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ
              ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
                (Fin 2) (IntLocalizedAt p hp) ℚ).symm
                  (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) =
          GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ
              ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
                GeneralLinearCoordinate.entry (Fin 2)
                  (IntLocalizedAt p hp) i j)
      rw [BialgEquiv.apply_symm_apply]
      simp
    change
      ((fixedTargetIntegralToCover p hp).baseChange ℚ)
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ).symm
              (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) =
        (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p hp).genericFibreEquiv.symm
          ((AffineGroupHopf.directProductFst
            ModularCurveShimura.rationalGroup
            (AffineGroupHopf.multiplicativeGroup ℚ))
              (GeneralLinearCoordinate.entry (Fin 2) ℚ i j))
    rw [hentry]
    rw [AffineGroupHopf.Hom.baseChange_tmul]
    rw [AffineGroupHopf.directProductFst_apply]
    change
      (1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
          (GeneralLinearCoordinate.entry (Fin 2)
              (IntLocalizedAt p hp) i j ⊗ₜ[IntLocalizedAt p hp]
            (1 : LaurentPolynomial (IntLocalizedAt p hp))) =
        (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p hp).genericFibreEquiv.symm
          (GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
            (1 : LaurentPolynomial ℚ))
    apply (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
      p hp).genericFibreEquiv.injective
    have hright :
        (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p hp).genericFibreEquiv.toMulEquiv
            ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
              p hp).genericFibreEquiv.symm
                (GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
                  (1 : LaurentPolynomial ℚ))) =
          GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
            (1 : LaurentPolynomial ℚ) :=
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p hp).genericFibreEquiv.apply_symm_apply _
    rw [hright]
    change
      tensorBialgEquivCongr
          (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ)
          (multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ)
        (tensorBaseChangeBialgEquiv (IntLocalizedAt p hp) ℚ
          (GeneralLinearCoordinate.Coordinate (Fin 2)
            (IntLocalizedAt p hp))
          (LaurentPolynomial (IntLocalizedAt p hp))
            ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
              (GeneralLinearCoordinate.entry (Fin 2)
                  (IntLocalizedAt p hp) i j ⊗ₜ[IntLocalizedAt p hp]
                (1 : LaurentPolynomial (IntLocalizedAt p hp))))) =
        GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
          (1 : LaurentPolynomial ℚ)
    rw [tensorBaseChangeBialgEquiv_tmul, tensorBialgEquivCongr_tmul,
      GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
    rw [← Algebra.TensorProduct.one_def]
    rw [map_one, GeneralLinearCoordinate.coordinateMap_entry, one_mul]
    have hone :
        multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ
          (1 : ((AffineGroupHopf.multiplicativeGroup
            (IntLocalizedAt p hp)).baseChange ℚ).Coord) =
          (1 : (AffineGroupHopf.multiplicativeGroup ℚ).Coord) :=
      map_one _
    rw [hone]
  exact AlgHom.congr_fun h x

/-- The fixed standard cover level `GL_2(Z_p) <= GL_2(Q_p)`. -/
noncomputable def fixedCoverPAdicLevel
    (p : ℕ) (hp : p.Prime) :
    PAdicLevel p hp ModularCurveShimura.rationalGroup := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨(FixedStandardIntegralModelAtP.generalLinearTwo
    p hp).padicIntegralLevel p⟩

/-- The fixed standard target level
`(GL_2 x G_m)(Z_p) <= (GL_2 x G_m)(Q_p)`. -/
noncomputable def fixedTargetPAdicLevel
    (p : ℕ) (hp : p.Prime) :
    PAdicLevel p hp ModularCurveToricTarget.group := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨(FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
    p hp).padicIntegralLevel p⟩

/-- The fixed target p-adic level maps into the fixed cover p-adic level. -/
theorem fixedTargetPAdicLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) :
    (fixedTargetPAdicLevel p hp).MapsTo (fixedCoverPAdicLevel p hp)
      ModularCurveToricTarget.toCover := by
  letI : Fact p.Prime := ⟨hp⟩
  exact FixedStandardIntegralModelAtP.map_padicIntegralLevel_le p
    (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
      p hp)
    (FixedStandardIntegralModelAtP.generalLinearTwo p hp)
    (fixedTargetIntegralToCover p hp)
    ModularCurveToricTarget.toCover
    (fixedTargetIntegralToCover_genericFibre p hp)

end VasiuICM
