import RequestProject.Vasiu.OriginalAffineDifferentialEquiv

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual basic-open restrictions of the ORIGINAL differential sheaf localize.
No numerator-extension or power-kernel premise is supplied. The restriction
linear map follows exact baseline ModuleSectionBasicOpenLocalization,
blob 7c86626a77dcde06c6cf6af245a4610d0be7ef42; unused frame imports omitted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

def originalModuleBasicRestriction {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (a : Γ(X, U)) :
    letI : Module Γ(X, U) Γ(M, X.basicOpen a) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen a) := by
  letI : Module Γ(X, U) Γ(M, X.basicOpen a) :=
    Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
  exact
    { toFun := M.presheaf.map (homOfLE (X.basicOpen_le a)).op
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => M.map_smul (homOfLE (X.basicOpen_le a)) r x }

theorem originalDifferentialBasicRestriction_isLocalizedModule
    {K : Type u} [CommRing K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (U : X.Opens) (hU : IsAffineOpen U) (a : Γ(X, U)) :
    letI : Module Γ(X, U) Γ(f.kaehler, X.basicOpen a) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
    IsLocalizedModule (Submonoid.powers a) (originalModuleBasicRestriction f.kaehler a) := by
  let W := X.basicOpen a
  have hW : IsAffineOpen W := hU.basicOpen a
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra W
  letI : IsScalarTower K Γ(X, U) Γ(X, W) := by
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    have h := congrArg (fun φ => φ.hom k)
      (f.constToPresheaf.naturality (homOfLE (X.basicOpen_le a)).op)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h
    exact h
  letI : IsLocalization.Away a Γ(X, W) := hU.isLocalization_basicOpen a
  letI : Module Γ(X, U) Γ(f.kaehler, W) :=
    Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
  letI : IsScalarTower Γ(X, U) Γ(X, W) Γ(f.kaehler, W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let κ := KaehlerDifferential.map K K Γ(X, U) Γ(X, W)
  letI : IsLocalizedModule (Submonoid.powers a) κ :=
    KaehlerDifferential.isLocalizedModule_map K Γ(X, U) Γ(X, W) (Submonoid.powers a)
  let eU := affineKaehlerSectionsEquiv f U hU
  let eW := (affineKaehlerSectionsEquiv f W hW).restrictScalars Γ(X, U)
  let ψ := eW.toLinearMap.comp (κ.comp eU.symm.toLinearMap)
  have hψ : ψ = originalModuleBasicRestriction f.kaehler a := by
    apply LinearMap.ext
    intro x
    have hres := affineKaehlerSectionsEquiv_symm_res f U W hU hW (X.basicOpen_le a) x
    exact (congrArg (affineKaehlerSectionsEquiv f W hW) hres.symm).trans
      ((affineKaehlerSectionsEquiv f W hW).apply_symm_apply _)
  rw [← hψ]
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers a)
    (κ.comp eU.symm.toLinearMap) eW

end VasiuICM

#print axioms VasiuICM.originalDifferentialBasicRestriction_isLocalizedModule
