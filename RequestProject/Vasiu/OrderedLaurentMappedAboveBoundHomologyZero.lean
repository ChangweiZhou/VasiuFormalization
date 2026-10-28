import RequestProject.Vasiu.OrderedLaurentWeightHomologyFinite
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Above the actual finite ordered cover bound, every zero-preserving
module functor has zero mapped homology. This uses the literal absent terms,
not finite generation, completion exactness, or a quasi-isomorphism claim. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (R S : Type u) [CommRing R] [CommRing S]
variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.PreservesZeroMorphisms]

theorem orderedLaurentMappedAboveBoundHomology_isZero
    (N : ℕ) (n : ℤ) (q : ℕ) (hq : N ≤ q) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (orderedLaurentWeightCochainComplex R N n)).homology q) := by
  let C := orderedLaurentWeightCochainComplex R N n
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj C
  have hC : IsZero (C.X q) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => (orderedLaurentWeightCochainComplex_term_eq_zero R N n hq x).trans
      (orderedLaurentWeightCochainComplex_term_eq_zero R N n hq y).symm⟩
  have hK : IsZero (K.X q) := F.map_isZero hC
  apply HomologicalComplex.ExactAt.isZero_homology
  exact (K.sc q).exact_of_isZero_X₂ hK

end VasiuICM
#print axioms VasiuICM.orderedLaurentMappedAboveBoundHomology_isZero
