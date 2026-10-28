import RequestProject.Vasiu.ProjectiveFormalFreeNativeReduction
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! The native homology of the actual reduced complex agrees with scalar
restriction of its quotient-ring homology. This is the actual exact
restriction-of-scalars functor, not a freeness assumption. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R) (a : ℕ)

private instance quotientRestrictScalars_preservesHomology :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).PreservesHomology where
  preservesKernels f := inferInstance
  preservesCokernels f := inferInstance

def coefficientQuotientRestrictedHomologyIso
    (C : CochainComplex (ModuleCat (R ⧸ I ^ a)) ℕ) (q : ℕ) :
    (((ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj C).homology q ≅
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).obj (C.homology q) :=
  (C.sc q).mapHomologyIso (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a)))

theorem coefficientQuotientRestrictedHomologyIso_naturality
    {C D : CochainComplex (ModuleCat (R ⧸ I ^ a)) ℕ} (f : C ⟶ D) (q : ℕ) :
    HomologicalComplex.homologyMap
      (((ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).mapHomologicalComplex
        (ComplexShape.up ℕ)).map f) q ≫
      (coefficientQuotientRestrictedHomologyIso R I a D q).hom =
    (coefficientQuotientRestrictedHomologyIso R I a C q).hom ≫
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).map
        (HomologicalComplex.homologyMap f q) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ q).map f)
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a)))

/-- The actual cycle-class square, expressed through the original chosen
native homology data. Its K and π are the original cycles presentation,
not a replacement finite free module. -/
theorem coefficientQuotientRestrictedHomologyIso_cycleClass
    (C : CochainComplex (ModuleCat (R ⧸ I ^ a)) ℕ) (q : ℕ) :
    (((ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj C).homologyπ q ≫
      (coefficientQuotientRestrictedHomologyIso R I a C q).hom =
    (((C.sc q).homologyData.left.map
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a)))).cyclesIso).hom ≫
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).map
        (C.sc q).homologyData.left.π :=
  ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom _ _

def orderedLaurentReducedNativeHomologyIso (N : ℕ) (n : ℤ) (q : ℕ) :
    (orderedLaurentWeightReducedCochainComplex R N n I a).homology q ≅
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).obj
        ((orderedLaurentWeightCochainComplex (R ⧸ I ^ a) N n).homology q) :=
  coefficientQuotientRestrictedHomologyIso R I a
    (orderedLaurentWeightCochainComplex (R ⧸ I ^ a) N n) q

end VasiuICM
#print axioms VasiuICM.coefficientQuotientRestrictedHomologyIso
#print axioms VasiuICM.coefficientQuotientRestrictedHomologyIso_naturality
#print axioms VasiuICM.coefficientQuotientRestrictedHomologyIso_cycleClass
