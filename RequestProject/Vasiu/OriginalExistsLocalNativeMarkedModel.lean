import RequestProject.Vasiu.OriginalLocalNativeMarkedModel
import RequestProject.Vasiu.OriginalArbitrarySourceNativeWeierstrassModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-only local marked native models. Neither a presentation nor a
native marking is input: both are produced from the original abelian curve,
its actual intrinsic three-basis, and invertibility of three. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore

theorem exists_local_native_marked_model
    {R : Type u} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : R)) (s : Spec (.of R)) :
    ∃ U : (Spec (.of R)).affineOpens,
      ∃ V : (Spec (.of Γ(Spec (.of R),U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        A.HasNativeMarkedLocalModel P Q (V.1.ι ≫ U.2.fromSpec) := by
  obtain ⟨U,V,hs,ho,hm⟩ :=
    A.exists_local_pointed_native_weierstrass_model_arbitrarySource s
  refine ⟨U,V,hs,ho,?_⟩
  letI : IsAffine V.1.toScheme := V.2
  exact A.nativeMarkedLocalModel_of_pointedNativeModel P Q hb h3
    (V.1.ι ≫ U.2.fromSpec) hm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_local_native_marked_model
