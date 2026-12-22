import RequestProject.Vasiu.OriginalPointedNativeWeierstrassModel
import RequestProject.Vasiu.OriginalArbitrarySourcePointedEllipticModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-only local pointed native Weierstrass models over arbitrary
schemes. The isomorphism is to the existing projectiveScheme and yOriginSection;
no identification of its group multiplication is asserted in this module. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_local_pointed_native_weierstrass_model_arbitrarySource
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] (s : S) :
    ∃ U : S.affineOpens,
      ∃ V : (Spec (.of Γ(S,U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        HasPointedNativeWeierstrassModel (A.baseChange (V.1.ι ≫ U.2.fromSpec)) := by
  obtain ⟨U,V,hs,hopen,hmodel⟩ :=
    A.exists_local_pointed_elliptic_model_arbitrarySource s
  refine ⟨U,V,hs,hopen,?_⟩
  letI : IsAffine V.1.toScheme := V.2
  exact pointedNativeWeierstrassModel_of_pointedEllipticCubicModel
    (A.baseChange (V.1.ι ≫ U.2.fromSpec)) hmodel

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_local_pointed_native_weierstrass_model_arbitrarySource
