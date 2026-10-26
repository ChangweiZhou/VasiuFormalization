import RequestProject.Vasiu.OpenModuleHomApp

/-! Canonical further restriction of actual open module morphisms. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable {X : Scheme.{u}} (M N : X.Modules) {U W : X.Opens}

def openModuleRestrictionIso (hWU : W ≤ U) :
    M.restrict W.ι ≅ (M.restrict U.ι).restrict (X.homOfLE hWU) :=
  ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hWU).symm).app M) ≪≫
    ((Scheme.Modules.restrictFunctorComp (X.homOfLE hWU) U.ι).app M)

def restrictOpenModuleHom (hWU : W ≤ U)
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) :
    M.restrict W.ι ⟶ N.restrict W.ι :=
  (openModuleRestrictionIso M hWU).hom ≫
    (Scheme.Modules.restrictFunctor (X.homOfLE hWU)).map φ ≫
    (openModuleRestrictionIso N hWU).inv

private theorem openHom_transport_app
    (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    (T : X.Opens) (hTU : T ≤ U) (B : U.toScheme.Opens)
    (hB : B = U.ι ⁻¹ᵁ T) (hC : U.ι ''ᵁ B = T) (s : Γ(M,T)) :
    N.presheaf.map (eqToHom hC.symm).op
      (Scheme.Modules.Hom.app φ B (M.presheaf.map (eqToHom hC).op s)) =
      openModuleHomApp M N U T φ hTU s := by
  subst B
  letI := restrictionUnit_app_isIso N U T hTU
  apply (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictAdjunction U.ι).unit.app N).val.app (op T))).1
  change N.presheaf.map (homOfLE (U.ι.image_preimage_le T)).op
      (N.presheaf.map (eqToHom hC.symm).op
        (Scheme.Modules.Hom.app φ (U.ι ⁻¹ᵁ T) (M.presheaf.map (eqToHom hC).op s))) =
    Scheme.Modules.Hom.app ((Scheme.Modules.restrictAdjunction U.ι).unit.app N) T
      (openModuleHomApp M N U T φ hTU s)
  rw [openModuleHomApp_unit, ← ConcreteCategory.comp_apply,
    ← CategoryTheory.Functor.map_comp]
  have he : (eqToHom hC.symm).op ≫ (homOfLE (U.ι.image_preimage_le T)).op =
      𝟙 (op (U.ι.opensFunctor.obj (U.ι ⁻¹ᵁ T))) := Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id]
  rfl

/-- Further restriction preserves the literal original-section application. -/
theorem openModuleHomApp_restrict (hWU : W ≤ U)
    (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    (T : X.Opens) (hTW : T ≤ W) (s : Γ(M,T)) :
    openModuleHomApp M N W T (restrictOpenModuleHom M N hWU φ) hTW s =
      openModuleHomApp M N U T φ (hTW.trans hWU) s := by
  let O := W.ι ⁻¹ᵁ T
  let B := X.homOfLE hWU ''ᵁ O
  let D := W.ι ''ᵁ O
  let E := (X.homOfLE hWU ≫ U.ι) ''ᵁ O
  let C := U.ι ''ᵁ B
  have hD : D = T := by
    dsimp only [D,O]
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hTW]
  have hE : E = D := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun f : W.toScheme ⟶ X => Set.image (fun x => f x) (O : Set W.toScheme))
      (X.homOfLE_ι hWU)
  have hC : C = E := (Scheme.Hom.comp_image (X.homOfLE hWU) U.ι O).symm
  have hCT : C = T := hC.trans (hE.trans hD)
  have hB : B = U.ι ⁻¹ᵁ T := by
    calc
      B = U.ι ⁻¹ᵁ C := (U.ι.preimage_image_eq B).symm
      _ = _ := congrArg (fun Z => U.ι ⁻¹ᵁ Z) hCT
  rw [← openHom_transport_app M N φ T (hTW.trans hWU) B hB hCT s]
  letI := restrictionUnit_app_isIso N W T hTW
  apply (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictAdjunction W.ι).unit.app N).val.app (op T))).1
  change Scheme.Modules.Hom.app ((Scheme.Modules.restrictAdjunction W.ι).unit.app N) T
      (openModuleHomApp M N W T (restrictOpenModuleHom M N hWU φ) hTW s) =
    Scheme.Modules.Hom.app ((Scheme.Modules.restrictAdjunction W.ι).unit.app N) T
      (N.presheaf.map (eqToHom hCT.symm).op
        (Scheme.Modules.Hom.app φ B (M.presheaf.map (eqToHom hCT).op s)))
  rw [openModuleHomApp_unit]
  change N.presheaf.map (eqToHom hE.symm).op
      (N.presheaf.map (eqToHom hC.symm).op
        (Scheme.Modules.Hom.app φ B
          (M.presheaf.map (eqToHom hC).op
            (M.presheaf.map (eqToHom hE).op
              (M.presheaf.map (homOfLE (W.ι.image_preimage_le T)).op s))))) =
    N.presheaf.map (homOfLE (W.ι.image_preimage_le T)).op
      (N.presheaf.map (eqToHom hCT.symm).op
        (Scheme.Modules.Hom.app φ B (M.presheaf.map (eqToHom hCT).op s)))
  have hM : M.presheaf.map (homOfLE (W.ι.image_preimage_le T)).op ≫
      M.presheaf.map (eqToHom hE).op ≫ M.presheaf.map (eqToHom hC).op =
      M.presheaf.map (eqToHom hCT).op := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
  have hN : N.presheaf.map (eqToHom hC.symm).op ≫
      N.presheaf.map (eqToHom hE.symm).op =
      N.presheaf.map (eqToHom hCT.symm).op ≫
        N.presheaf.map (homOfLE (W.ι.image_preimage_le T)).op := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
  have hm := ConcreteCategory.congr_hom hM s
  have hn := ConcreteCategory.congr_hom hN
    (Scheme.Modules.Hom.app φ B (M.presheaf.map (eqToHom hCT).op s))
  change M.presheaf.map (eqToHom hC).op
      (M.presheaf.map (eqToHom hE).op (M.presheaf.map (homOfLE (W.ι.image_preimage_le T)).op s)) =
    M.presheaf.map (eqToHom hCT).op s at hm
  rw [hm]
  exact hn
end VasiuICM
#print axioms VasiuICM.openModuleHomApp_restrict
