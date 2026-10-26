import RequestProject.Vasiu.AffineOpenHomOfSectionsApply
import RequestProject.Vasiu.AffineModuleGlobalSectionsFaithful

/-! Faithfulness on an actual affine open from the PRODUCED Spec source counit.
Equality of original top-section maps is used, not assumed equality on subopens. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

theorem restrictFunctor_map_injective_of_isIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIso f] {M N : Y.Modules} (φ ψ : M ⟶ N)
    (h : (restrictFunctor f).map φ = (restrictFunctor f).map ψ) : φ = ψ := by
  let e : restrictFunctor f ⋙ restrictFunctor (inv f) ≅ 𝟭 Y.Modules :=
    (restrictFunctorComp (inv f) f).symm ≪≫
      restrictFunctorCongr (IsIso.inv_hom_id f) ≪≫ restrictFunctorId
  have hh := congrArg (fun k => (restrictFunctor (inv f)).map k) h
  have hφ := e.hom.naturality φ
  have hψ := e.hom.naturality ψ
  change ((restrictFunctor (inv f)).map ((restrictFunctor f).map φ)) ≫ e.hom.app N =
    e.hom.app M ≫ φ at hφ
  change ((restrictFunctor (inv f)).map ((restrictFunctor f).map ψ)) ≫ e.hom.app N =
    e.hom.app M ≫ ψ at hψ
  apply (cancel_epi (e.hom.app M)).mp
  exact hφ.symm.trans ((congrArg (fun k => k ≫ e.hom.app N) hh).trans hψ)

theorem openModuleHomApp_top_eq_implies_app_top {Y : Scheme.{u}}
    (M N : Y.Modules) (U : Y.Opens)
    (φ ψ : M.restrict U.ι ⟶ N.restrict U.ι)
    (h : ∀ s : Γ(M,U), openModuleHomApp M N U U φ le_rfl s =
      openModuleHomApp M N U U ψ le_rfl s) :
    Scheme.Modules.Hom.app φ ⊤ = Scheme.Modules.Hom.app ψ ⊤ := by
  letI := restrictionUnit_app_isIso M U U le_rfl
  have hh : Scheme.Modules.Hom.app φ (U.ι ⁻¹ᵁ U) =
      Scheme.Modules.Hom.app ψ (U.ι ⁻¹ᵁ U) := by
    ext x
    obtain ⟨s,hs⟩ := (ConcreteCategory.bijective_of_isIso
      (((restrictAdjunction U.ι).unit.app M).val.app (op U))).2 x
    subst x
    have hc := congrArg (fun y =>
      Scheme.Modules.Hom.app ((restrictAdjunction U.ι).unit.app N) U y) (h s)
    dsimp only at hc
    rw [openModuleHomApp_unit, openModuleHomApp_unit] at hc
    exact hc
  have ht : ∀ V, V = U.ι ⁻¹ᵁ U →
      Scheme.Modules.Hom.app φ V = Scheme.Modules.Hom.app ψ V := by
    intro V hV
    subst V
    exact hh
  exact ht ⊤ U.ι_preimage_self.symm

/-- Pin the native global-section forgetful normalization before actual charts. -/
theorem affineModuleHom_ext_of_app_top {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} [IsIso M.fromTildeΓ] (φ ψ : M ⟶ N)
    (h : Scheme.Modules.Hom.app φ ⊤ = Scheme.Modules.Hom.app ψ ⊤) : φ = ψ := by
  apply affineModuleHom_ext_of_global
  ext s
  exact ConcreteCategory.congr_hom h s

theorem affineOpenHom_ext {Y : Scheme.{u}} (M N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U)
    [IsIso ((M.restrict hU.fromSpec).fromTildeΓ)]
    (φ ψ : M.restrict U.ι ⟶ N.restrict U.ι)
    (h : ∀ s : Γ(M,U), openModuleHomApp M N U U φ le_rfl s =
      openModuleHomApp M N U U ψ le_rfl s) : φ = ψ := by
  let βM : (M.restrict U.ι).restrict hU.isoSpec.inv ≅ M.restrict hU.fromSpec :=
    ((restrictFunctorComp hU.isoSpec.inv U.ι).symm.app M)
  let βN : (N.restrict U.ι).restrict hU.isoSpec.inv ≅ N.restrict hU.fromSpec :=
    ((restrictFunctorComp hU.isoSpec.inv U.ι).symm.app N)
  let Φ := βM.inv ≫ (restrictFunctor hU.isoSpec.inv).map φ ≫ βN.hom
  let Ψ := βM.inv ≫ (restrictFunctor hU.isoSpec.inv).map ψ ≫ βN.hom
  have htop := openModuleHomApp_top_eq_implies_app_top M N U φ ψ h
  have hr : Scheme.Modules.Hom.app ((restrictFunctor hU.isoSpec.inv).map φ) ⊤ =
      Scheme.Modules.Hom.app ((restrictFunctor hU.isoSpec.inv).map ψ) ⊤ := by
    change Scheme.Modules.Hom.app φ (hU.isoSpec.inv ''ᵁ ⊤) =
      Scheme.Modules.Hom.app ψ (hU.isoSpec.inv ''ᵁ ⊤)
    have ht : ∀ V, V = ⊤ → Scheme.Modules.Hom.app φ V = Scheme.Modules.Hom.app ψ V := by
      intro V hV
      subst V
      exact htop
    apply ht
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso]
  have hglobal : Scheme.Modules.Hom.app Φ ⊤ = Scheme.Modules.Hom.app Ψ ⊤ := by
    dsimp only [Φ,Ψ]
    simp only [Scheme.Modules.Hom.comp_app]
    rw [hr]
  have hspec : Φ = Ψ := affineModuleHom_ext_of_app_top Φ Ψ hglobal
  apply restrictFunctor_map_injective_of_isIso hU.isoSpec.inv φ ψ
  have hcancel := (cancel_epi βM.inv).mp hspec
  exact (cancel_mono βN.hom).mp hcancel

end VasiuICM
#print axioms VasiuICM.affineOpenHom_ext
