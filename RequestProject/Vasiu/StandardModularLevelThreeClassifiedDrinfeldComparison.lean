import RequestProject.Vasiu.StandardModularLevelThreeClassifiedAffinePoint
import RequestProject.Vasiu.StandardModularLevelThreeDrinfeldPointCoordinates

/-! # The unique original classifier retains the actual intrinsic marking

Starting with a genuine intrinsic three-basis on a globally presented equation,
the existing coordinate classifier supplies the unique original algebra map and
marked variable change. The constructed natural point equivalence sends that
same basis to the original pullback's two prescribed marking sections.
The target basis proof is produced by actual carrier transport; it is not an
extra input. This statement does not identify representing-scheme base change
or give local presentations for arbitrary elliptic families.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassCubic
open VasiuFLT.ModularCurve

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]

/-- The unique classifier transports the original intrinsic point to the
literal ordered marking of the original universal-family pullback. -/
theorem existsUnique_originalMarkedPullback_withDrinfeldMarking
    (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ))
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    ∃ f g : AffineCoordinateRing W →ₐ[T] T,
      ∃ hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g),
        (affineGroupSection W f).1 = b.1.1.1 ∧
        (affineGroupSection W g).1 = b.1.2.1 ∧
        OriginalMarkedDrinfeldClassification R (affineMarkedPresentation W hu f g hL)
          (affineMarkedDrinfeldPoint W hu f g hL b) := by
  obtain ⟨f, g, hL, hf, hg⟩ :=
    exists_affineCoordinates_of_drinfeldThreePoint W (isUnit_of_mul_isUnit_left hu) b
  exact ⟨f, g, hL, hf, hg,
    affineMarkedDrinfeldPoint_classification R W hu f g hL b hf hg⟩

end VasiuICM.StandardModularIntegralLevelThree
