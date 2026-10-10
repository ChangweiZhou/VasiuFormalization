import RequestProject.Vasiu.StandardModularLevelThreeMarkedDrinfeldComparison
import RequestProject.Vasiu.StandardModularLevelThreeUniversalMarkedFamily

/-! # The unique classifier transports a fixed marked intrinsic point

The actual coordinate classifier fixes both the algebra map and the marked
variable change. Its constructed point equivalence carries an intrinsic point
with the given two marking sections to the original pullback's marking.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory WeierstrassCubic

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]

/-- Attach the actual point comparison to the existing unique marked classifier. -/
theorem existsUnique_originalMarkedPullback_withMarkedPoint
    (M : MarkedPresentation T)
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection)
    (hsecond : b.1.2.1 = M.secondSection) :
    ∃! phi : CoordinateRing R →ₐ[R] T,
      ∃! C : WeierstrassCurve.VariableChange T,
        ∃ hC : (originalMarkedPullback R phi).variableChange C = M,
          ((originalMarkedPullback R phi).drinfeldPointsEquivOfChange
              M C hC 3 T b).1.1.1 = (originalMarkedPullback R phi).firstSection ∧
          ((originalMarkedPullback R phi).drinfeldPointsEquivOfChange
              M C hC 3 T b).1.2.1 = (originalMarkedPullback R phi).secondSection := by
  obtain ⟨phi, ⟨C, hC, hCUnique⟩, hphiUnique⟩ := existsUnique_originalMarkedPullback R M
  refine ⟨phi, ⟨C, ⟨hC, ?_⟩, ?_⟩, ?_⟩
  · exact (originalMarkedPullback R phi).drinfeldPointsEquivOfChange_marking
      M C hC b hfirst hsecond
  · intro D hD
    obtain ⟨hD, _⟩ := hD
    exact hCUnique D hD
  · intro psi hpsi
    apply hphiUnique psi
    obtain ⟨D, ⟨hD, _⟩, _⟩ := hpsi
    refine ⟨D, hD, ?_⟩
    intro E hE
    exact (originalMarkedPullback R psi).variableChange_injective (hE.trans hD.symm)

end VasiuICM.StandardModularIntegralLevelThree
