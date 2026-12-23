import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.LocalizedIntegers
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.StandardModularPGL2IntegralModel

/-!
# Fixed standard integral models on the modular path

The legacy `IntegralModelAtP` carrier asks for the repository predicate named
`AffineGroupHopf.IsReductive`, which the hostile review showed to be only a
weighted-root-generation condition.  This focused carrier instead records an
actual identification with one of the fixed standard modular models and an
actual generic-fibre isomorphism.

It constructs the standard `GL_2/Z_(p)`, `(GL_2 x G_m)/Z_(p)`, and represented
`PGL_2/Z_(p)` models without a reductivity parameter.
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

/-- The exact standard integral models used by the modular production path.
The represented adjoint image is included alongside the three generic
standard-model kinds. -/
inductive FixedStandardIntegralModelKind (p : ℕ) (hp : p.Prime)
  | standard (kind : StandardModularGroupKind)
  | representedPGL2

namespace FixedStandardIntegralModelKind

/-- The represented integral group attached to a fixed modular model kind. -/
noncomputable def group (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelKind p hp ->
      AffineGroupHopf (IntLocalizedAt p hp)
  | .standard kind => kind.group (IntLocalizedAt p hp)
  | .representedPGL2 => GL2AdjointIntegralModel.integralPGL2 p hp

/-- Every fixed model kind has flat coordinate algebra, by its explicit
coordinate construction. -/
theorem group_flat (p : ℕ) (hp : p.Prime)
    (kind : FixedStandardIntegralModelKind p hp) :
    Module.Flat (IntLocalizedAt p hp) (kind.group p hp).Coord := by
  cases kind with
  | standard kind =>
      exact StandardModularModelIdentification.model_flat kind
  | representedPGL2 =>
      exact GL2AdjointIntegralModel.integralPGL2_flat p hp

end FixedStandardIntegralModelKind

/-- An actual coordinate Hopf-algebra identification with one of the exact
fixed integral models on the modular path. -/
structure FixedStandardIntegralModelIdentification
    (p : ℕ) (hp : p.Prime)
    (G : AffineGroupHopf (IntLocalizedAt p hp)) where
  kind : FixedStandardIntegralModelKind p hp
  coordEquiv : G.Coord ≃ₐc[IntLocalizedAt p hp] (kind.group p hp).Coord

namespace FixedStandardIntegralModelIdentification

/-- Promote one of the generic standard-model identifications to the integral
fixed-model family. -/
noncomputable def ofStandard (p : ℕ) (hp : p.Prime)
    {G : AffineGroupHopf (IntLocalizedAt p hp)}
    (C : StandardModularModelIdentification G) :
    FixedStandardIntegralModelIdentification p hp G where
  kind := .standard C.kind
  coordEquiv := C.coordEquiv

/-- The represented integral adjoint image identifies with itself. -/
noncomputable def representedPGL2 (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelIdentification p hp
      (GL2AdjointIntegralModel.integralPGL2 p hp) where
  kind := .representedPGL2
  coordEquiv := BialgEquiv.refl _ _

/-- Flatness transports from the exact fixed model along the carried
coordinate equivalence. -/
theorem isFlat {p : ℕ} {hp : p.Prime}
    {G : AffineGroupHopf (IntLocalizedAt p hp)}
    (C : FixedStandardIntegralModelIdentification p hp G) : G.IsFlat := by
  letI : Module.Flat (IntLocalizedAt p hp) (C.kind.group p hp).Coord :=
    C.kind.group_flat p hp
  exact Module.Flat.of_linearEquiv C.coordEquiv.toLinearEquiv

end FixedStandardIntegralModelIdentification

-- Lean 4.31: structure field universes are no longer inferred; name it.
universe uFSM in
/-- An integral model on the narrow modular route, certified by an actual
standard-model identification instead of the legacy reductivity predicate. -/
structure FixedStandardIntegralModelAtP (p : ℕ) (hp : p.Prime)
    (G : AffineGroupHopf ℚ) where
  model : AffineGroupHopf.{0, uFSM} (IntLocalizedAt p hp)
  standardModel : FixedStandardIntegralModelIdentification p hp model
  genericFibreEquiv : (model.baseChange ℚ).Coord ≃ₐc[ℚ] G.Coord

namespace FixedStandardIntegralModelAtP

/-- The actual standard multiplicative model over `Z_(p)`, with no
reductivity parameter. -/
noncomputable def multiplicative (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp
      (AffineGroupHopf.multiplicativeGroup ℚ) where
  model := AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp)
  standardModel :=
    FixedStandardIntegralModelIdentification.ofStandard p hp
      (StandardModularModelIdentification.multiplicative
        (IntLocalizedAt p hp))
  genericFibreEquiv :=
    multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ

/-- The actual standard `GL_2/Z_(p)` model, with no reductivity parameter. -/
noncomputable def generalLinearTwo (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp
      (GeneralLinearCoordinate.affineGroup (Fin 2) ℚ) where
  model := GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp)
  standardModel :=
    FixedStandardIntegralModelIdentification.ofStandard p hp
      (StandardModularModelIdentification.generalLinearTwo
        (IntLocalizedAt p hp))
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
    FixedStandardIntegralModelIdentification.ofStandard p hp
      (StandardModularModelIdentification.generalLinearTwoTimesMultiplicative
        (IntLocalizedAt p hp))
  genericFibreEquiv :=
    (tensorBaseChangeBialgEquiv (IntLocalizedAt p hp) ℚ
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp))
      (LaurentPolynomial (IntLocalizedAt p hp))).trans
      (tensorBialgEquivCongr
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) ℚ)
        (multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ))

/-- The exact represented `PGL_2/Z_(p)` integral model, including its actual
rational generic-fibre equivalence. -/
noncomputable def representedPGL2 (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp GL2Adjoint.pgl2 where
  model := GL2AdjointIntegralModel.integralPGL2 p hp
  standardModel :=
    FixedStandardIntegralModelIdentification.representedPGL2 p hp
  genericFibreEquiv :=
    GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv p hp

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
