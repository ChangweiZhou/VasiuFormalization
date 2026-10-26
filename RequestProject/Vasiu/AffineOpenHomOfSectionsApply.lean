import RequestProject.Vasiu.AffineChartHomOfSections
import RequestProject.Vasiu.OpenModuleHomApp

/-! Exact original-section application of the canonical Spec-to-open descent.
All transports are native equality restrictions; no module comparison premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

variable {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

theorem affineChartSectionsEquiv_symm_apply (s : Γ(M,U)) :
    (affineChartSectionsEquiv M U hU).symm s =
      M.presheaf.map (eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by
        rw [Scheme.Hom.image_top_eq_opensRange,hU.opensRange_fromSpec])).op s := by
  apply (affineChartSectionsEquiv M U hU).injective
  rw [LinearEquiv.apply_symm_apply, affineChartSectionsEquiv_apply]
  symm
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  have he : (eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by
        rw [Scheme.Hom.image_top_eq_opensRange,hU.opensRange_fromSpec])).op ≫
      (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by
        rw [Scheme.Hom.image_top_eq_opensRange,hU.opensRange_fromSpec])).op =
      𝟙 (op U) := Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id]
  rfl

private theorem affineChartHom_transport_app
    (φ : M.restrict hU.fromSpec ⟶ N.restrict hU.fromSpec)
    (B : (Spec Γ(Y,U)).Opens) (hB : B = ⊤)
    (hC : hU.fromSpec ''ᵁ B = U) (s : Γ(M,U)) :
    N.presheaf.map (eqToHom hC.symm).op
      (Scheme.Modules.Hom.app φ B
        (M.presheaf.map (eqToHom hC).op s)) =
    affineChartSectionsEquiv N U hU
      (moduleSpecΓFunctor.map φ ((affineChartSectionsEquiv M U hU).symm s)) := by
  subst B
  rw [affineChartSectionsEquiv_symm_apply, affineChartSectionsEquiv_apply]
  rfl

theorem affineChartHomToOpen_apply
    (φ : M.restrict hU.fromSpec ⟶ N.restrict hU.fromSpec) (s : Γ(M,U)) :
    openModuleHomApp M N U U (affineChartHomToOpen M N U hU φ) le_rfl s =
    affineChartSectionsEquiv N U hU
      (moduleSpecΓFunctor.map φ ((affineChartSectionsEquiv M U hU).symm s)) := by
  letI : IsIso U.toSpecΓ := hU.isoSpec.isIso_hom
  let O := U.ι ⁻¹ᵁ U
  let B := hU.isoSpec.hom ''ᵁ O
  let D := U.ι ''ᵁ O
  let E := (U.toSpecΓ ≫ hU.fromSpec) ''ᵁ O
  let C := hU.fromSpec ''ᵁ B
  have hB : B = ⊤ := by
    dsimp only [B,O]
    rw [Scheme.Opens.ι_preimage_self, Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.opensRange_of_isIso]
  have hD : D = U := by
    dsimp only [D,O]
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_idem]
  have hE : E = D := by
    dsimp only [E,D]
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun f : U.toScheme ⟶ Y =>
      Set.image (fun x => f x) (O : Set U.toScheme)) hU.toSpecΓ_fromSpec
  have hC : C = E := by
    exact (Scheme.Hom.comp_image U.toSpecΓ hU.fromSpec O).symm
  have hCU : C = U := hC.trans (hE.trans hD)
  rw [← affineChartHom_transport_app M N U hU φ B hB hCU s]
  letI := restrictionUnit_app_isIso N U U le_rfl
  apply (ConcreteCategory.bijective_of_isIso
    (((restrictAdjunction U.ι).unit.app N).val.app (op U))).1
  change Scheme.Modules.Hom.app ((restrictAdjunction U.ι).unit.app N) U
      (openModuleHomApp M N U U (affineChartHomToOpen M N U hU φ) le_rfl s) =
    Scheme.Modules.Hom.app ((restrictAdjunction U.ι).unit.app N) U
      (N.presheaf.map (eqToHom hCU.symm).op
        (Scheme.Modules.Hom.app φ B (M.presheaf.map (eqToHom hCU).op s)))
  rw [openModuleHomApp_unit]
  change N.presheaf.map (eqToHom hE.symm).op
      (N.presheaf.map (eqToHom hC.symm).op
        (Scheme.Modules.Hom.app φ B
          (M.presheaf.map (eqToHom hC).op
            (M.presheaf.map (eqToHom hE).op
              (M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s))))) =
    N.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op
      (N.presheaf.map (eqToHom hCU.symm).op
        (Scheme.Modules.Hom.app φ B (M.presheaf.map (eqToHom hCU).op s)))
  have hM : M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op ≫
      M.presheaf.map (eqToHom hE).op ≫ M.presheaf.map (eqToHom hC).op =
      M.presheaf.map (eqToHom hCU).op := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
  have hN : N.presheaf.map (eqToHom hC.symm).op ≫
      N.presheaf.map (eqToHom hE.symm).op =
      N.presheaf.map (eqToHom hCU.symm).op ≫
        N.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
  have hm := ConcreteCategory.congr_hom hM s
  change M.presheaf.map (eqToHom hC).op
      (M.presheaf.map (eqToHom hE).op
        (M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s)) = _ at hm
  rw [hm]
  exact ConcreteCategory.congr_hom hN _

theorem affineOpenHomOfSections_apply
    [IsIso ((M.restrict hU.fromSpec).fromTildeΓ)]
    (L : Γ(M,U) →ₗ[Γ(Y,U)] Γ(N,U)) (s : Γ(M,U)) :
    openModuleHomApp M N U U (affineOpenHomOfSections M N U hU L) le_rfl s = L s := by
  rw [affineOpenHomOfSections, affineChartHomToOpen_apply,
    affineChartHomOfSections_global]

end VasiuICM
#print axioms VasiuICM.affineChartHomToOpen_apply
#print axioms VasiuICM.affineOpenHomOfSections_apply
