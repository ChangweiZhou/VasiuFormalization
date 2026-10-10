import RequestProject.Vasiu.StandardModularLevelThreeClassifiedInputPackages

/-! # The intrinsic classified fibre comparison without supplied packages

Both input finite-level packages are constructed from the actual original
tensor packages and marked-change equivalence. The resulting prescribed-basis
fibre is compared with the literal original modular fibre over the computed
classifier, retaining its actual base projection. The intrinsic endpoint
constructs the coordinate presentation from the original three-basis.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : MarkedPresentation T)
variable (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)

/-- The actual compatible fibre uses the two constructed finite input packages. -/
def classifiedInputCompatibleFibre (i : StandardModularDistinguishedCompatible.Level R) : Scheme :=
  classifiedCompatibleFibre R M b i
    (classifiedInputLevelPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
    (classifiedInputLevelPackage R M i.1)

def classifiedInputCompatibleFibreStruct (i : StandardModularDistinguishedCompatible.Level R) :
    classifiedInputCompatibleFibre R M b i ⟶ Spec (CommRingCat.of T) :=
  classifiedCompatibleFibreStruct R M b i
    (classifiedInputLevelPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
    (classifiedInputLevelPackage R M i.1)

/-- The original modular fibre comparison has no representing-package hypothesis. -/
def classifiedInputCompatibleFibreIso
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    (i : StandardModularDistinguishedCompatible.Level R) :
    classifiedInputCompatibleFibre R M b i ≅
      pullback (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom)) :=
  classifiedCompatibleFibreIso R M b hfirst hsecond i
    (classifiedInputLevelPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
    (classifiedInputLevelPackage R M i.1)

@[reassoc] theorem classifiedInputCompatibleFibreIso_over
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    (i : StandardModularDistinguishedCompatible.Level R) :
    (classifiedInputCompatibleFibreIso R M b hfirst hsecond i).hom ≫
      pullback.snd (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom)) =
      classifiedInputCompatibleFibreStruct R M b i :=
  classifiedCompatibleFibreIso_over R M b hfirst hsecond i
    (classifiedInputLevelPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
    (classifiedInputLevelPackage R M i.1)

/-- A globally presented elliptic equation with an actual intrinsic three-basis
has the original finite-fibre pullback comparisons, with every package constructed. -/
theorem exists_originalIntrinsicCompatibleFibre_withoutPackages
    (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ))
    (bW : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    ∃ f g : AffineCoordinateRing W →ₐ[T] T,
      ∃ hL : VasiuFLT.ModularCurve.IsLevelPStructure W 3 (affineCoordinateMarking W f g),
        (affineGroupSection W f).1 = bW.1.1.1 ∧
        (affineGroupSection W g).1 = bW.1.2.1 ∧
        ∀ j : StandardModularDistinguishedCompatible.Level R,
          ∃ e : classifiedInputCompatibleFibre R (affineMarkedPresentation W hu f g hL)
              (affineMarkedDrinfeldPoint W hu f g hL bW) j ≅
                pullback (StandardModularDistinguishedCompatible.struct R j)
                  (Spec.map (CommRingCat.ofHom
                    (originalMarkedClassifier R (affineMarkedPresentation W hu f g hL)).toRingHom)),
            e.hom ≫ pullback.snd (StandardModularDistinguishedCompatible.struct R j)
                (Spec.map (CommRingCat.ofHom
                  (originalMarkedClassifier R (affineMarkedPresentation W hu f g hL)).toRingHom)) =
              classifiedInputCompatibleFibreStruct R (affineMarkedPresentation W hu f g hL)
                (affineMarkedDrinfeldPoint W hu f g hL bW) j := by
  obtain ⟨f, g, hL, hf, hg, hcompare⟩ :=
    exists_originalIntrinsicCompatibleFibreComparisons R W hu bW
  refine ⟨f, g, hL, hf, hg, ?_⟩
  intro j
  exact hcompare j
    (classifiedInputLevelPackage R (affineMarkedPresentation W hu f g hL)
      (StandardModularDistinguishedCompatible.baseLevel R).1)
    (classifiedInputLevelPackage R (affineMarkedPresentation W hu f g hL) j.1)

end VasiuICM.StandardModularIntegralLevelThree
