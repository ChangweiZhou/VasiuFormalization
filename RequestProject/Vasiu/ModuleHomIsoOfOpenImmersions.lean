--  Arbitrary open-immersion cover conservativity.
import RequestProject.Vasiu.ModuleHomIsoOfCover
import RequestProject.Vasiu.OpenModuleHomApp

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

theorem moduleHom_app_bijective_of_open_immersion_pullback
    {X Y : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (j : Y ⟶ X) [IsOpenImmersion j] (W : X.Opens)
    (hW : W ≤ j.opensRange) [IsIso ((Scheme.Modules.pullback j).map φ)] :
    Function.Bijective (Hom.app φ W) := by
  haveI : IsIso ((Scheme.Modules.restrictFunctor j).map φ) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback j) φ).mpr
      inferInstance
  have hb : Function.Bijective (Hom.app φ (j ''ᵁ (j ⁻¹ᵁ W))) := by
    exact (ConcreteCategory.isIso_iff_bijective
      (Hom.app ((Scheme.Modules.restrictFunctor j).map φ) (j ⁻¹ᵁ W))).mp inferInstance
  have he : j ''ᵁ (j ⁻¹ᵁ W) = W :=
    (j.image_preimage_eq_opensRange_inf W).trans (inf_eq_right.mpr hW)
  exact he ▸ hb

theorem moduleHom_isIso_of_open_immersion_pullbacks
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type v} (Y : ι → Scheme.{u}) (j : ∀ i, Y i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hcover : (⨆ i, (j i).opensRange) = ⊤)
    (hlocal : ∀ i, IsIso ((Scheme.Modules.pullback (j i)).map φ)) : IsIso φ := by
  apply moduleHom_isIso_of_cover φ (fun i => (j i).opensRange) hcover
  intro i W hW
  letI := hlocal i
  exact moduleHom_app_bijective_of_open_immersion_pullback φ (j i) W hW

end VasiuICM
#print axioms VasiuICM.moduleHom_isIso_of_open_immersion_pullbacks
