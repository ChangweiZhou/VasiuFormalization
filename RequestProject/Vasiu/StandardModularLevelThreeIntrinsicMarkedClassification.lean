import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeMarking
import RequestProject.Vasiu.StandardModularLevelThreeUniversalMarkedFamily

/-! # The original universal marked equation classifies intrinsic three-bases

An arbitrary intrinsic Drinfeld basis on a globally presented elliptic
Weierstrass equation supplies its actual coordinate marking. The accepted
universal-family theorem then constructs the unique algebra map and unique
marked change of variables. Both original scheme sections remain identified.
This does not assert local presentations or descent for arbitrary families,
or a canonical generic Shimura comparison.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassCubic
open VasiuFLT.ModularCurve

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (W : WeierstrassCurve T) [W.IsElliptic]
local notation "G" => projectiveCommGroupScheme W
local notation "S" => Spec (CommRingCat.of T)

/-- Classification from the original intrinsic basis, with no supplied
coordinate-level predicate or affine-chart factorization. -/
theorem existsUnique_originalMarkedPullback_of_intrinsicThreeBasis
    (hu : IsUnit ((3 : T) * W.Δ))
    (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    ∃ f g : AffineCoordinateRing W →ₐ[T] T,
      ∃ hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g),
        affineGroupSection W f = P ∧ affineGroupSection W g = Q ∧
        ∃! phi : CoordinateRing R →ₐ[R] T,
          ∃! C : WeierstrassCurve.VariableChange T,
            (originalMarkedPullback R phi).variableChange C =
              (⟨W, hu, affineCoordinateMarking W f g, hL⟩ : MarkedPresentation T) := by
  obtain ⟨f, g, hf, hg, hL⟩ := exists_affineCoordinates_of_intrinsicThreeBasis W
    (isUnit_of_mul_isUnit_left hu) P Q h
  refine ⟨f, g, hL, hf, hg, ?_⟩
  exact existsUnique_originalMarkedPullback R
    (⟨W, hu, affineCoordinateMarking W f g, hL⟩ : MarkedPresentation T)

end VasiuICM.StandardModularIntegralLevelThree

#check VasiuICM.StandardModularIntegralLevelThree.existsUnique_originalMarkedPullback_of_intrinsicThreeBasis
