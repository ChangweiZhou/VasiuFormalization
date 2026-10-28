import RequestProject.Vasiu.OrderedLaurentShiftedTerms
import RequestProject.Vasiu.OrderedLaurentShiftedBiproductDifferential

/-! The actual chart-first shifted cochains are canonically isomorphic to
the finite biproduct of their scalar weight complexes. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {J : Type} [Fintype J] (d : J → ℤ) (n : ℤ)

def orderedLaurentShiftedCochainIso :
    orderedLaurentShiftedBiproduct R N d n ≅
      orderedLaurentShiftedCochainComplex R N d n :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => orderedLaurentShiftedBiproductTermIso R N d n q ≪≫
      (orderedLaurentShiftedTermEquiv R N d n (q+1)).toModuleIso)
    (by
      intro q k hqk
      change q+1=k at hqk
      subst k
      rw [orderedLaurentShiftedCochainComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      funext S
      apply Subtype.ext
      funext j
      exact congrArg (fun x : OrderedLaurentWeightTerm R N (q+2) (n-d j) => (x S).val)
        (orderedLaurentShiftedBiproductTermIso_differential R N d n q j s).symm)

theorem orderedLaurentShiftedCochain_homology_finite (hN : 0 < N) (q : ℕ) :
    Module.Finite R ((orderedLaurentShiftedCochainComplex R N d n).homology q) := by
  letI : Module.Finite R
      ((orderedLaurentShiftedBiproduct R N d n).homology q) :=
    orderedLaurentShiftedBiproduct_homology_finite R N d n hN q
  let e : (orderedLaurentShiftedBiproduct R N d n).homology q ≅
      (orderedLaurentShiftedCochainComplex R N d n).homology q :=
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) q).mapIso
    (orderedLaurentShiftedCochainIso R N d n)
  exact Module.Finite.of_surjective e.hom.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedCochainIso
#print axioms VasiuICM.orderedLaurentShiftedCochain_homology_finite
