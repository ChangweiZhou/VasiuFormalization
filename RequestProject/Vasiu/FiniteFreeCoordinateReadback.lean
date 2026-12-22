import RequestProject.Vasiu.FiniteFreePullbackCoordinates
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules

theorem finiteFreeSheafSectionsEquiv_apply (X : Scheme.{u}) (U : X.Opens)
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (s : Γ((SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules),U)) (i : ι) :
    finiteFreeSheafSectionsEquiv X U ι s i = Hom.app (freeCoordinate X i) U s := by
  let F := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let family : ι → X.Modules := fun _ => SheafOfModules.unit X.ringCatSheaf
  letI : HasBiproduct family := HasBiproduct.of_hasProduct family
  have hc : (biproduct.isoCoproduct family).inv ≫ biproduct.π family i =
      freeCoordinate X i := by
    apply Sigma.hom_ext
    intro j
    simp [family,biproduct.isoCoproduct_inv,freeCoordinate,SheafOfModules.ιFree,
      biproduct.ι_π]
  have he : (F.mapIso ((biproduct.isoCoproduct family).symm ≪≫
      biproduct.isoProduct family) ≪≫ asIso (piComparison F family) ≪≫
      ModuleCat.piIsoPi (fun j => F.obj (family j))).hom ≫
      ModuleCat.ofHom (LinearMap.proj i) = F.map (freeCoordinate X i) := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,asIso_hom,Category.assoc,
      ModuleCat.piIsoPi_hom_ker_subtype,piComparison_comp_π]
    rw [← F.map_comp]
    congr 1
    have hSimpa := hc
    simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,
      biproduct.isoProduct_hom,limit.lift_π] at hSimpa ⊢
    exact hSimpa
  exact ConcreteCategory.congr_hom he s

end VasiuICM
#print axioms VasiuICM.finiteFreeSheafSectionsEquiv_apply
