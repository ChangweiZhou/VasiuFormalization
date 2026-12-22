import RequestProject.Vasiu.StandardModularLevelThreeMarkedGroupFamily
import RequestProject.Vasiu.StandardModularLevelThreeIntrinsicMarkedClassification

/-! # Actual group-family comparison from the original intrinsic basis

The original input sections determine their own affine coordinates. The
unique original-family classifier is then realized as an actual marked
projective isomorphism and a cartesian family square. This statement concerns
globally presented equations; arbitrary elliptic-family presentation/descent
remain separate geometric obligations; origin, addition and all multiplication
morphisms are proved compatible for the constructed actual isomorphism.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra WeierstrassCubic VasiuFLT.ModularCurve

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (W : WeierstrassCurve T) [W.IsElliptic]
local notation "G" => projectiveCommGroupScheme W
local notation "S" => Spec (CommRingCat.of T)

/-- The intrinsic basis supplies a unique classifier and an actual marked
pullback comparison with the original universal projective family. -/
theorem existsUnique_originalIntrinsicMarkedGroupFamilyIso
    (hu : IsUnit ((3 : T) * W.Δ))
    (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    ∃ f g : AffineCoordinateRing W →ₐ[T] T,
      ∃ hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g),
        affineGroupSection W f = P ∧ affineGroupSection W g = Q ∧
        ∃! phi : CoordinateRing R →ₐ[R] T,
          ∃! C : WeierstrassCurve.VariableChange T,
            (originalMarkedPullback R phi).variableChange C =
                (⟨W, hu, affineCoordinateMarking W f g, hL⟩ : MarkedPresentation T) ∧
              ∃ e : projectiveScheme W ≅
                  projectiveScheme (originalMarkedPullback R phi).curve,
                e.hom ≫ structureMorphism (originalMarkedPullback R phi).curve =
                    structureMorphism W ∧
                P.1 ≫ e.hom = (originalMarkedPullback R phi).firstSection ∧
                Q.1 ≫ e.hom = (originalMarkedPullback R phi).secondSection ∧
                yOriginSection W ≫ e.hom =
                  yOriginSection (originalMarkedPullback R phi).curve ∧
                (∀ n : ℕ, (projectiveCommGroupScheme W).mulByN n ≫ e.hom =
                  e.hom ≫ (projectiveCommGroupScheme (originalMarkedPullback R phi).curve).mulByN n) ∧
                (∃ e₂ : ProjectiveSquare W ⟶
                    ProjectiveSquare (originalMarkedPullback R phi).curve,
                  e₂ ≫ pullback.fst (structureMorphism (originalMarkedPullback R phi).curve)
                    (structureMorphism (originalMarkedPullback R phi).curve) =
                    pullback.fst (structureMorphism W) (structureMorphism W) ≫ e.hom ∧
                  e₂ ≫ pullback.snd (structureMorphism (originalMarkedPullback R phi).curve)
                    (structureMorphism (originalMarkedPullback R phi).curve) =
                    pullback.snd (structureMorphism W) (structureMorphism W) ≫ e.hom ∧
                  projectiveAddition W ≫ e.hom =
                    e₂ ≫ projectiveAddition (originalMarkedPullback R phi).curve) ∧
                IsPullback
                  (e.hom ≫ projectiveCoefficientMap (universalCurve R) phi.toRingHom)
                  (structureMorphism W) (structureMorphism (universalCurve R))
                  (Spec.map (CommRingCat.ofHom phi.toRingHom)) := by
  obtain ⟨f, g, hf, hg, hL⟩ := exists_affineCoordinates_of_intrinsicThreeBasis W
    (isUnit_of_mul_isUnit_left hu) P Q h
  let M : MarkedPresentation T := ⟨W, hu, affineCoordinateMarking W f g, hL⟩
  have hfirst : M.firstSection = P.1 := by
    change affineAlgSection W (affineEquationAlgHom W hL.equation_P) = P.1
    have hcoord : affineEquationAlgHom W hL.equation_P = f := by
      apply affineCoordinateAlgHom_ext W <;>
        simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y, affineCoordinateMarking]
    rw [hcoord]
    exact congrArg Subtype.val hf
  have hsecond : M.secondSection = Q.1 := by
    change affineAlgSection W (affineEquationAlgHom W hL.equation_Q) = Q.1
    have hcoord : affineEquationAlgHom W hL.equation_Q = g := by
      apply affineCoordinateAlgHom_ext W <;>
        simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y, affineCoordinateMarking]
    rw [hcoord]
    exact congrArg Subtype.val hg
  refine ⟨f, g, hL, hf, hg, ?_⟩
  simpa only [hfirst, hsecond] using! existsUnique_originalMarkedGroupFamilyIso R M

end VasiuICM.StandardModularIntegralLevelThree

#check VasiuICM.StandardModularIntegralLevelThree.existsUnique_originalIntrinsicMarkedGroupFamilyIso
