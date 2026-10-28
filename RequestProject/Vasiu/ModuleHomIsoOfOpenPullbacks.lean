--  Conservativity of actual open pullbacks.
import RequestProject.Vasiu.ModuleHomIsoOfCover
import RequestProject.Vasiu.OpenModuleHomApp

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- An isomorphism after the genuine open pullback is already bijective on
every original section domain contained in that open. -/
theorem moduleHom_app_bijective_of_open_pullback
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) (U W : X.Opens)
    (hWU : W ≤ U) [IsIso ((Scheme.Modules.pullback U.ι).map φ)] :
    Function.Bijective (Hom.app φ W) := by
  haveI : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) φ).mpr
      inferInstance
  have hb : Function.Bijective
      (Hom.app φ (U.ι ''ᵁ (U.ι ⁻¹ᵁ W))) := by
    exact (ConcreteCategory.isIso_iff_bijective
      (Hom.app ((Scheme.Modules.restrictFunctor U.ι).map φ) (U.ι ⁻¹ᵁ W))).mp
        inferInstance
  have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] using inf_eq_right.mpr hWU
  exact he ▸ hb

/-- No affine or separatedness assumption: actual open pullbacks along a
cover jointly reflect isomorphisms of module sheaves. -/
theorem moduleHom_isIso_of_open_pullbacks
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type v} (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (hlocal : ∀ i, IsIso ((Scheme.Modules.pullback (U i).ι).map φ)) :
    IsIso φ := by
  apply moduleHom_isIso_of_cover φ U hcover
  intro i W hW
  letI := hlocal i
  exact moduleHom_app_bijective_of_open_pullback φ (U i) W hW

end VasiuICM
#print axioms VasiuICM.moduleHom_isIso_of_open_pullbacks
