import RequestProject.Vasiu.OrderedLaurentWeightHomologyFinite
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! The canonical finite biproduct of the actual weight complexes. Native
additive-functor comparison gives its homology and degreewise module models. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {J : Type} [Fintype J] (d : J → ℤ) (n : ℤ)

def orderedLaurentShiftedBiproduct : CochainComplex (ModuleCat R) ℕ :=
  ⨁ (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j))

def orderedLaurentShiftedBiproductHomologyIso (q : ℕ) :
    (orderedLaurentShiftedBiproduct R N d n).homology q ≅
      ModuleCat.of R (∀ j : J,
        (orderedLaurentWeightCochainComplex R N (n-d j)).homology q) :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) q).mapBiproduct _ ≪≫
    ModuleCat.biproductIsoPi _

theorem orderedLaurentShiftedBiproduct_homology_finite (hN : 0 < N) (q : ℕ) :
    Module.Finite R ((orderedLaurentShiftedBiproduct R N d n).homology q) := by
  letI (j : J) : Module.Finite R
      ((orderedLaurentWeightCochainComplex R N (n-d j)).homology q) :=
    orderedLaurentWeightHomology_finite R (n-d j) hN q
  exact Module.Finite.of_surjective
    (orderedLaurentShiftedBiproductHomologyIso R N d n q).inv.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

def orderedLaurentShiftedBiproductTermIso (q : ℕ) :
    (orderedLaurentShiftedBiproduct R N d n).X q ≅
      ModuleCat.of R (∀ j : J, OrderedLaurentWeightTerm R N (q+1) (n-d j)) :=
  (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q).mapBiproduct _ ≪≫
    ModuleCat.biproductIsoPi _

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedBiproductHomologyIso
#print axioms VasiuICM.orderedLaurentShiftedBiproduct_homology_finite
#print axioms VasiuICM.orderedLaurentShiftedBiproductTermIso
