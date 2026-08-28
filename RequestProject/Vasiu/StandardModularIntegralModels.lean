import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.LocalizedIntegers
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.StandardModularGroupModels

/-!
# Fixed standard integral models on the modular path

The legacy `IntegralModelAtP` carrier asks for the repository predicate named
`AffineGroupHopf.IsReductive`, which the hostile review showed to be only a
weighted-root-generation condition.  This focused carrier instead records an
actual identification with one of the fixed standard modular models and an
actual generic-fibre isomorphism.

It constructs the standard `GL_2/Z_(p)` and `(GL_2 x G_m)/Z_(p)` models
without a reductivity parameter.  This does not repair the legacy carrier or
provide the still-missing `PGL_2` model.
-/

namespace VasiuICM

open scoped TensorProduct

noncomputable local instance integralGL2Hopf (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

noncomputable local instance rationalGL2Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

/-- An integral model on the narrow modular route, certified by an actual
standard-model identification instead of the legacy reductivity predicate. -/
structure FixedStandardIntegralModelAtP (p : ℕ) (hp : p.Prime)
    (G : AffineGroupHopf ℚ) where
  model : AffineGroupHopf (IntLocalizedAt p hp)
  standardModel : StandardModularModelIdentification model
  genericFibreEquiv : (model.baseChange ℚ).Coord ≃ₐc[ℚ] G.Coord

namespace FixedStandardIntegralModelAtP

/-- The actual standard multiplicative model over `Z_(p)`, with no
reductivity parameter. -/
noncomputable def multiplicative (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp
      (AffineGroupHopf.multiplicativeGroup ℚ) where
  model := AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp)
  standardModel :=
    StandardModularModelIdentification.multiplicative (IntLocalizedAt p hp)
  genericFibreEquiv :=
    multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ

/-- The actual standard `GL_2/Z_(p)` model, with no reductivity parameter. -/
noncomputable def generalLinearTwo (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp
      (GeneralLinearCoordinate.affineGroup (Fin 2) ℚ) where
  model := GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp)
  standardModel :=
    StandardModularModelIdentification.generalLinearTwo (IntLocalizedAt p hp)
  genericFibreEquiv :=
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) (IntLocalizedAt p hp) ℚ

/-- The actual standard `(GL_2 x G_m)/Z_(p)` model, with no reductivity
parameter. -/
noncomputable def generalLinearTwoTimesMultiplicative
    (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp
      (AffineGroupHopf.directProduct
        (GeneralLinearCoordinate.affineGroup (Fin 2) ℚ)
        (AffineGroupHopf.multiplicativeGroup ℚ)) where
  model := AffineGroupHopf.directProduct
    (GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp))
    (AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp))
  standardModel :=
    StandardModularModelIdentification.generalLinearTwoTimesMultiplicative
      (IntLocalizedAt p hp)
  genericFibreEquiv :=
    (tensorBaseChangeBialgEquiv (IntLocalizedAt p hp) ℚ
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp))
      (LaurentPolynomial (IntLocalizedAt p hp))).trans
      (tensorBialgEquivCongr
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) ℚ)
        (multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ))

/-- The integral coordinate algebra is flat, derived from its fixed standard
model identification. -/
theorem model_flat {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf ℚ}
    (M : FixedStandardIntegralModelAtP p hp G) :
    Module.Flat (IntLocalizedAt p hp) M.model.Coord :=
  M.standardModel.isFlat

/-- The generic-fibre comparison as a represented group morphism in the
contravariant coordinate orientation. -/
noncomputable def genericFibreComparison {p : ℕ} {hp : p.Prime}
    {G : AffineGroupHopf ℚ} (M : FixedStandardIntegralModelAtP p hp G) :
    AffineGroupHopf.Hom (M.model.baseChange ℚ) G :=
  M.genericFibreEquiv.symm.toBialgHom

/-- The generic-fibre comparison is an actual represented-group
isomorphism. -/
theorem genericFibreComparison_isIsomorphism {p : ℕ} {hp : p.Prime}
    {G : AffineGroupHopf ℚ} (M : FixedStandardIntegralModelAtP p hp G) :
    M.genericFibreComparison.IsIsomorphism :=
  M.genericFibreEquiv.symm.bijective

end FixedStandardIntegralModelAtP
end VasiuICM
