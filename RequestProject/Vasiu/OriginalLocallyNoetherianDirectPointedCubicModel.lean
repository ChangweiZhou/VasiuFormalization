import RequestProject.Vasiu.OriginalLocallyNoetherianPointedCubicIsomorphism
import RequestProject.Vasiu.AbelianSchemeIteratedBaseChangeIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual direct base change along the produced open immersion carries
the same cubic model. Transport uses the canonical carrier isomorphism, which
also preserves the original identity section; no carrier equality is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Collapse the iterated actual family by the canonical pullback-pasting iso. -/
theorem pointedHomogeneousFilteredCubicModel_of_iterated
    {S T W : Scheme.{u}} [IsAffine W]
    (A : AbelianSchemeCore S) (g : T ⟶ S) (j : W ⟶ T)
    (hmodel : HasPointedHomogeneousFilteredCubicModel ((A.baseChange g).baseChange j)) :
    HasPointedHomogeneousFilteredCubicModel (A.baseChange (j ≫ g)) := by
  obtain ⟨a1,a2,a3,a4,a6,φ,hiso,hover,hpoint⟩ := hmodel
  letI : IsIso φ := hiso
  let e := A.iteratedBaseChangeCarrierIso g j
  refine ⟨a1,a2,a3,a4,a6,e.inv ≫ φ,inferInstance,?_,?_⟩
  · rw [Category.assoc, hover]
    exact A.iteratedBaseChangeCarrierIso_inv_hom g j
  · rw [← Category.assoc]
    change ((A.baseChange (j ≫ g)).one ≫
      (A.iteratedBaseChangeCarrierIso g j).inv) ≫ φ = _
    rw [A.iteratedBaseChangeCarrierIso_one_inv g j]
    exact hpoint

/-- For every point of a locally noetherian source, an actual open immersion
through that point has a DIRECT original base-changed family isomorphic over
its affine base to an actual homogeneous filtered cubic. -/
theorem exists_local_pointed_cubic_isomorphism_of_locallyNoetherian
    {S : Scheme.{u}} [IsLocallyNoetherian S]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom] (s : S) :
    ∃ U : S.affineOpens,
      ∃ V : (Spec (.of Γ(S,U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        HasPointedHomogeneousFilteredCubicModel
          (A.baseChange (V.1.ι ≫ U.2.fromSpec)) := by
  obtain ⟨U,V,hs,hopen,hmodel⟩ :=
    A.exists_iterated_local_pointed_cubic_isomorphism_of_locallyNoetherian s
  refine ⟨U,V,hs,hopen,?_⟩
  letI : IsAffine V.1.toScheme := V.2
  exact A.pointedHomogeneousFilteredCubicModel_of_iterated U.2.fromSpec V.1.ι hmodel

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedHomogeneousFilteredCubicModel_of_iterated
#print axioms VasiuICM.AbelianSchemeCore.exists_local_pointed_cubic_isomorphism_of_locallyNoetherian
