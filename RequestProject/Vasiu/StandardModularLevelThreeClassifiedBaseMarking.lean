import RequestProject.Vasiu.StandardModularLevelThreeClassifiedDrinfeldComparison
import RequestProject.Vasiu.StandardModularDistinguishedDrinfeldPoint
import RequestProject.Vasiu.StandardModularLevelThreeMarkedCoefficientSections

/-! # The unique classifier retains the original coefficient-pulled marking

The actual point transported by the unique admissible change is identified
with coefficient base change of the previously constructed original basis.
Both points have the same literal sections, proved using the cartesian
coefficient square and the affine quotient evaluations. No comparison of
markings is an input, and the coefficient ring need not be reduced.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory WeierstrassCubic


variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]

local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The existing original basis, on the literal coefficient-pulled equation. -/
def originalPullbackDrinfeldPoint (phi : CoordinateRing R →ₐ[R] T) :
    (projectiveCommGroupScheme (originalMarkedPullback R phi).curve).DrinfeldPoints
      (R := T) 3 T :=
  coefficientDrinfeldBaseMarking (universalCurve R) phi.toRingHom 3
    (distinguishedDrinfeldPoint R)

theorem originalPullbackDrinfeldPoint_sections (phi : CoordinateRing R →ₐ[R] T) :
    (originalPullbackDrinfeldPoint R phi).1.1.1 = (originalMarkedPullback R phi).firstSection ∧
      (originalPullbackDrinfeldPoint R phi).1.2.1 = (originalMarkedPullback R phi).secondSection :=
  MarkedPresentation.coefficientDrinfeldBaseMarking_sections
    (universalMarkedPresentation R) phi.toRingHom (distinguishedDrinfeldPoint R) rfl rfl

/-- The unique original classifier identifies the entire actual three-point with
the base change of the proved original basis, without a target-marking hypothesis. -/
theorem existsUnique_originalMarkedPullback_withOriginalBaseMarking
    (M : MarkedPresentation T)
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection) :
    ∃! phi : CoordinateRing R →ₐ[R] T,
      ∃! C : WeierstrassCurve.VariableChange T,
        ∃ hC : (originalMarkedPullback R phi).variableChange C = M,
          (originalMarkedPullback R phi).drinfeldPointsEquivOfChange
            M C hC 3 T b = originalPullbackDrinfeldPoint R phi := by
  obtain ⟨phi, ⟨C, hC, hCUnique⟩, hphiUnique⟩ := existsUnique_originalMarkedPullback R M
  refine ⟨phi, ⟨C, ⟨hC, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨hP, hQ⟩ := (originalMarkedPullback R phi).drinfeldPointsEquivOfChange_marking
      M C hC b hfirst hsecond
    obtain ⟨hP', hQ'⟩ := originalPullbackDrinfeldPoint_sections R phi
    exact (projectiveCommGroupScheme (originalMarkedPullback R phi).curve).drinfeldPoint_ext
      (R := T) 3 (hP.trans hP'.symm) (hQ.trans hQ'.symm)
  · intro D hD
    obtain ⟨hD, _⟩ := hD
    exact hCUnique D hD
  · intro psi hpsi
    apply hphiUnique psi
    obtain ⟨D, ⟨hD, _⟩, _⟩ := hpsi
    refine ⟨D, hD, ?_⟩
    intro E hE
    exact (originalMarkedPullback R psi).variableChange_injective (hE.trans hD.symm)

/-- An arbitrary intrinsic three-basis on a globally presented equation supplies
the classifier and the equality with the original pulled-back basis. -/
theorem exists_originalIntrinsicPullback_withOriginalBaseMarking
    (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ))
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    ∃ f g : AffineCoordinateRing W →ₐ[T] T,
      ∃ hL : VasiuFLT.ModularCurve.IsLevelPStructure W 3 (affineCoordinateMarking W f g),
        (affineGroupSection W f).1 = b.1.1.1 ∧
        (affineGroupSection W g).1 = b.1.2.1 ∧
        ∃! phi : CoordinateRing R →ₐ[R] T,
          ∃! C : WeierstrassCurve.VariableChange T,
            ∃ hC : (originalMarkedPullback R phi).variableChange C =
              affineMarkedPresentation W hu f g hL,
              (originalMarkedPullback R phi).drinfeldPointsEquivOfChange
                (affineMarkedPresentation W hu f g hL) C hC 3 T
                (affineMarkedDrinfeldPoint W hu f g hL b) =
                  originalPullbackDrinfeldPoint R phi := by
  obtain ⟨f, g, hL, hf, hg⟩ :=
    exists_affineCoordinates_of_drinfeldThreePoint W (isUnit_of_mul_isUnit_left hu) b
  refine ⟨f, g, hL, hf, hg, ?_⟩
  apply existsUnique_originalMarkedPullback_withOriginalBaseMarking R
    (affineMarkedPresentation W hu f g hL) (affineMarkedDrinfeldPoint W hu f g hL b)
  · rw [affineMarkedDrinfeldPoint_fst, affineMarkedPresentation_firstSection]
    exact hf.symm
  · rw [affineMarkedDrinfeldPoint_snd, affineMarkedPresentation_secondSection]
    exact hg.symm

end VasiuICM.StandardModularIntegralLevelThree
