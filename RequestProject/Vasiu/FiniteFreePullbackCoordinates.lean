import RequestProject.Vasiu.FiniteFreeSheafSections
import RequestProject.Vasiu.PullbackUnitSectionReadback

/-! Canonical free-coordinate projections commute with
actual pullback and the actual unit comparison. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

def freePullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (ι : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free (R := Y.ringCatSheaf) ι) ≅
      SheafOfModules.free (R := X.ringCatSheaf) ι :=
  have : PreservesColimitsOfSize.{u,u} (Scheme.Modules.pullback f) := inferInstance
  -- Mathlib v4.31: `mapFree` is now a morphism; the isomorphism is `mapFreeIso`.
  (SheafOfModules.mapFreeIso (Scheme.Modules.pullback f) ι (pullbackUnitIso f).symm).symm

/-- The actual i-th coordinate morphism, defined by its values on coproduct
inclusions. No section equivalence or tensor comparison is supplied. -/
def freeCoordinate (X : Scheme.{u}) {ι : Type u} [DecidableEq ι] (i : ι) :
    (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  Sigma.desc (fun j => if j = i then 𝟙 _ else 0)

@[simp, reassoc] theorem ιFree_freeCoordinate (X : Scheme.{u})
    {ι : Type u} [DecidableEq ι] (i j : ι) :
    SheafOfModules.ιFree (R := X.ringCatSheaf) j ≫ freeCoordinate X i = if j = i then 𝟙 _ else 0 := by
  simp [freeCoordinate,SheafOfModules.ιFree]

/-- Actual scheme pullback preserves each canonical coordinate, after applying
the canonical free and unit comparison isomorphisms. -/
theorem pullback_freeCoordinate {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} [DecidableEq ι] (i : ι) :
    (freePullbackIso f ι).hom ≫ freeCoordinate X i =
      (Scheme.Modules.pullback f).map (freeCoordinate Y i) ≫ (pullbackUnitIso f).hom := by
  apply (cancel_epi (freePullbackIso f ι).inv).mp
  apply Sigma.hom_ext
  intro j
  change SheafOfModules.ιFree (R := X.ringCatSheaf) j ≫
    ((freePullbackIso f ι).inv ≫ ((freePullbackIso f ι).hom ≫ freeCoordinate X i)) =
    SheafOfModules.ιFree (R := X.ringCatSheaf) j ≫
      ((freePullbackIso f ι).inv ≫ ((Scheme.Modules.pullback f).map (freeCoordinate Y i) ≫ (pullbackUnitIso f).hom))
  simp only [freePullbackIso] 
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ιFree_freeCoordinate]
  simp only [Iso.symm_inv, SheafOfModules.ιFree_mapFreeIso_hom_assoc, Iso.symm_hom]
  rw [← Functor.map_comp_assoc, ιFree_freeCoordinate]
  by_cases hij : j = i
  · rw [if_pos hij, if_pos hij, (Scheme.Modules.pullback f).map_id, Category.id_comp, Iso.inv_hom_id]
  · rw [if_neg hij, if_neg hij, (Scheme.Modules.pullback f).map_zero, zero_comp, comp_zero]

/-- The literal coordinate of an actual pulled-back section is the ring pullback
of the original coordinate. This supplies the canonical tensor pure formula. -/
theorem freeCoordinate_pullbackLocalSection {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} [DecidableEq ι] (i : ι) (U : Y.Opens)
    (s : Γ((SheafOfModules.free (R := Y.ringCatSheaf) ι : Y.Modules),U)) :
    Hom.app (freeCoordinate X i) (f ⁻¹ᵁ U)
      (Hom.app (freePullbackIso f ι).hom
        (f ⁻¹ᵁ U) (pullbackLocalSection f s)) =
      (f.app U).hom (Hom.app (freeCoordinate Y i) U s) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun k => Hom.app k (f ⁻¹ᵁ U)) (pullback_freeCoordinate f i))
    (pullbackLocalSection f s)
  change Hom.app (freeCoordinate X i) (f ⁻¹ᵁ U)
      (Hom.app (freePullbackIso f ι).hom
        (f ⁻¹ᵁ U) (pullbackLocalSection f s)) =
    Hom.app (pullbackUnitIso f).hom (f ⁻¹ᵁ U)
      (Hom.app ((Scheme.Modules.pullback f).map (freeCoordinate Y i)) (f ⁻¹ᵁ U)
        (pullbackLocalSection f s)) at h
  rw [← pullbackLocalSection_app] at h
  exact h.trans (pullbackUnitIso_hom_app_pullbackLocalSection f U
    (Hom.app (freeCoordinate Y i) U s))

end VasiuICM
#print axioms VasiuICM.pullback_freeCoordinate
#print axioms VasiuICM.freeCoordinate_pullbackLocalSection
