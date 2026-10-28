import RequestProject.Vasiu.FiniteFreePullbackCoordinates

/-! An actual finite free local trivialization pulls back to the literal
inverse-image open, with exactly the same finite index type. No flatness,
noetherianity or affineness of the target is required. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

def pullbackOpenTrivialization {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : Y.Modules) (U : Y.Opens) (ι : Type u)
    (e : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) ι) :
    ((Scheme.Modules.pullback g).obj M).restrict (g ⁻¹ᵁ U).ι ≅
      SheafOfModules.free (R := (g ⁻¹ᵁ U).toScheme.ringCatSheaf) ι :=
  (restrictFunctorIsoPullback (g ⁻¹ᵁ U).ι).app _ ≪≫
    (Scheme.Modules.pullbackComp (g ⁻¹ᵁ U).ι g).app M ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι g U).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (morphismRestrict g U) U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback (morphismRestrict g U)).mapIso
      ((restrictFunctorIsoPullback U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback (morphismRestrict g U)).mapIso e ≪≫
    freePullbackIso (morphismRestrict g U) ι

def pullbackComparisonOpenTrivialization {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules)
    (E : (Scheme.Modules.pullback g).obj M ≅ N)
    (U : Y.Opens) (ι : Type u)
    (e : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) ι) :
    N.restrict (g ⁻¹ᵁ U).ι ≅
      SheafOfModules.free (R := (g ⁻¹ᵁ U).toScheme.ringCatSheaf) ι :=
  (restrictFunctor (g ⁻¹ᵁ U).ι).mapIso E.symm ≪≫
    pullbackOpenTrivialization g M U ι e

end VasiuICM
#print axioms VasiuICM.pullbackOpenTrivialization
#print axioms VasiuICM.pullbackComparisonOpenTrivialization
