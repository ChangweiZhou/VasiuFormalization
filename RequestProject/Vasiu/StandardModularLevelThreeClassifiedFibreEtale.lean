import RequestProject.Vasiu.StandardModularLevelThreeClassifiedFibreFinite
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleEtale

/-! # The constructed classified fibre is finite etale surjective

The existing comparison and its base projection identify the actual input
structure map with the base change of the original prescribed-marking cover.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : MarkedPresentation T)

/-- Etaleness belongs to the constructed input fibre's actual structure map. -/
theorem classifiedInputCompatibleFibreStruct_etale
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    (i : StandardModularDistinguishedCompatible.Level R) :
    Etale (classifiedInputCompatibleFibreStruct R M b i) := by
  rw [← classifiedInputCompatibleFibreIso_over R M b hfirst hsecond i]
  infer_instance

/-- Surjectivity is transported from the same original prescribed-marking cover. -/
theorem classifiedInputCompatibleFibreStruct_surjective
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    (i : StandardModularDistinguishedCompatible.Level R) :
    Surjective (classifiedInputCompatibleFibreStruct R M b i) := by
  rw [← classifiedInputCompatibleFibreIso_over R M b hfirst hsecond i]
  infer_instance

theorem classifiedInputCompatibleFibreStruct_finite_etale_surjective
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    (i : StandardModularDistinguishedCompatible.Level R) :
    IsFinite (classifiedInputCompatibleFibreStruct R M b i) ∧
      Etale (classifiedInputCompatibleFibreStruct R M b i) ∧
      Surjective (classifiedInputCompatibleFibreStruct R M b i) :=
  ⟨classifiedInputCompatibleFibreStruct_finite R M b hfirst hsecond i,
    classifiedInputCompatibleFibreStruct_etale R M b hfirst hsecond i,
    classifiedInputCompatibleFibreStruct_surjective R M b hfirst hsecond i⟩

end VasiuICM.StandardModularIntegralLevelThree
