import RequestProject.Concrete.AffineGroupDirectProduct
import RequestProject.Concrete.GeneralLinearHopf
import Mathlib.RingTheory.Flat.Localization

/-!
# Fixed standard group models on the modular path

This module gives a narrow, constructive certificate for the represented
groups used by the modular cover and target: an actual coordinate Hopf-algebra
isomorphism to `G_m`, `GL_2`, or `GL_2 x G_m`.

It is deliberately not a definition of reductivity for arbitrary group
schemes.  The fixed standard models are reductive by the cited SGA 3 results,
but that source implication remains separate until the repository has an
honest intrinsic reductivity predicate.  In particular, this certificate
cannot be manufactured from the old weighted-root-generation datum.
-/

namespace VasiuICM

universe u

open scoped TensorProduct

/-- The fixed represented models needed by the current modular cover and
toric-target path. -/
inductive StandardModularGroupKind
  | multiplicative
  | generalLinearTwo
  | generalLinearTwoTimesMultiplicative

namespace StandardModularGroupKind

/-- The represented group attached to a fixed standard modular model. -/
noncomputable def group (k : Type u) [CommRing k] :
    StandardModularGroupKind -> AffineGroupHopf k
  | .multiplicative => AffineGroupHopf.multiplicativeGroup k
  | .generalLinearTwo => GeneralLinearCoordinate.affineGroup (Fin 2) k
  | .generalLinearTwoTimesMultiplicative =>
      AffineGroupHopf.directProduct
        (GeneralLinearCoordinate.affineGroup (Fin 2) k)
        (AffineGroupHopf.multiplicativeGroup k)

end StandardModularGroupKind

/-- An actual identification of a represented group with one of the fixed
standard modular models.  This is stronger than merely carrying the old
weighted-root-generation datum and is intentionally narrower than genuine
reductivity. -/
structure StandardModularModelIdentification {k : Type u} [CommRing k]
    (G : AffineGroupHopf k) : Type u where
  kind : StandardModularGroupKind
  coordEquiv : G.Coord ≃ₐc[k] (kind.group k).Coord

namespace StandardModularModelIdentification

/-- The determinant-localized coordinate algebra of `GL_2` is flat over its
base ring. -/
theorem generalLinearTwo_flat (k : Type u) [CommRing k] :
    Module.Flat k (GeneralLinearCoordinate.Coordinate (Fin 2) k) := by
  letI : Module.Flat k
      (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) k) := by
    infer_instance
  letI : Module.Flat (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) k)
      (GeneralLinearCoordinate.Coordinate (Fin 2) k) :=
    IsLocalization.flat
      (GeneralLinearCoordinate.Coordinate (Fin 2) k)
      (Submonoid.powers
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) k))
  exact Module.Flat.trans k
    (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) k)
    (GeneralLinearCoordinate.Coordinate (Fin 2) k)

/-- The standard multiplicative group identifies with itself. -/
noncomputable def multiplicative (k : Type u) [CommRing k] :
    StandardModularModelIdentification
      (AffineGroupHopf.multiplicativeGroup k) where
  kind := .multiplicative
  coordEquiv := BialgEquiv.refl k _

/-- The standard represented `GL_2` identifies with itself. -/
noncomputable def generalLinearTwo (k : Type u) [CommRing k] :
    StandardModularModelIdentification
      (GeneralLinearCoordinate.affineGroup (Fin 2) k) where
  kind := .generalLinearTwo
  coordEquiv := BialgEquiv.refl k _

/-- The standard represented product `GL_2 x G_m` identifies with itself. -/
noncomputable def generalLinearTwoTimesMultiplicative
    (k : Type u) [CommRing k] :
    StandardModularModelIdentification
      (AffineGroupHopf.directProduct
        (GeneralLinearCoordinate.affineGroup (Fin 2) k)
        (AffineGroupHopf.multiplicativeGroup k)) where
  kind := .generalLinearTwoTimesMultiplicative
  coordEquiv := BialgEquiv.refl k _

/-- A standard-model identification transports across an actual represented
group isomorphism. -/
noncomputable def transport {k : Type u} [CommRing k]
    {G H : AffineGroupHopf k} (C : StandardModularModelIdentification G)
    (e : G.Coord ≃ₐc[k] H.Coord) : StandardModularModelIdentification H where
  kind := C.kind
  coordEquiv := e.symm.trans C.coordEquiv

/-- Every fixed standard modular model has flat coordinate algebra. -/
theorem model_flat {k : Type u} [CommRing k]
    (kind : StandardModularGroupKind) :
    Module.Flat k (kind.group k).Coord := by
  cases kind with
  | multiplicative =>
      change Module.Flat k (LaurentPolynomial k)
      infer_instance
  | generalLinearTwo =>
      change Module.Flat k
        (GeneralLinearCoordinate.Coordinate (Fin 2) k)
      exact generalLinearTwo_flat k
  | generalLinearTwoTimesMultiplicative =>
      change Module.Flat k
        (GeneralLinearCoordinate.Coordinate (Fin 2) k ⊗[k]
          LaurentPolynomial k)
      letI : Module.Flat k
          (GeneralLinearCoordinate.Coordinate (Fin 2) k) :=
        generalLinearTwo_flat k
      infer_instance

/-- Flatness transports from the identified standard model to the represented
group. -/
theorem isFlat {k : Type u} [CommRing k] {G : AffineGroupHopf k}
    (C : StandardModularModelIdentification G) : Module.Flat k G.Coord := by
  letI : Module.Flat k (C.kind.group k).Coord := model_flat C.kind
  exact Module.Flat.of_linearEquiv C.coordEquiv.toLinearEquiv

end StandardModularModelIdentification
end VasiuICM
