import RequestProject.Vasiu.TildeCokernelSections

/-! # Sections of cokernels between genuinely trivial affine module sheaves

The actual tilde counit identifies a trivial module sheaf with the tilde of
its own global sections. Naturality then identifies its actual sheaf
cokernel with the tilde cokernel of the actual evaluated map.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

variable {R : CommRingCat.{u}} {M N : (Spec R).Modules}

theorem isIso_fromTildeΓ_of_unitIso
    (e : (SheafOfModules.unit (Spec R).ringCatSheaf : (Spec R).Modules) ≅ M) :
    IsIso M.fromTildeΓ :=
  isIso_fromTildeΓ_iff.mpr ⟨ModuleCat.of R R, ⟨tildeSelf ≪≫ e⟩⟩

/-- The cokernel comparison uses the counits for the actual source and target. -/
def affineFramedCokernelIso (f : M ⟶ N)
    (eM : (SheafOfModules.unit (Spec R).ringCatSheaf : (Spec R).Modules) ≅ M)
    (eN : (SheafOfModules.unit (Spec R).ringCatSheaf : (Spec R).Modules) ≅ N) :
    cokernel ((tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f)) ≅
      cokernel f := by
  letI := isIso_fromTildeΓ_of_unitIso eM
  letI := isIso_fromTildeΓ_of_unitIso eN
  exact cokernel.mapIso _ f (asIso M.fromTildeΓ) (asIso N.fromTildeΓ)
    (Scheme.Modules.fromTildeΓNatTrans.naturality f)

/-- Global sections of this actual sheaf cokernel are the quotient by the
range of its actual global-section map. -/
def affineFramedCokernelSectionsIso (f : M ⟶ N)
    (eM : (SheafOfModules.unit (Spec R).ringCatSheaf : (Spec R).Modules) ≅ M)
    (eN : (SheafOfModules.unit (Spec R).ringCatSheaf : (Spec R).Modules) ≅ N) :
    (moduleSpecΓFunctor (R := R)).obj (cokernel f) ≅
      ModuleCat.of R ((moduleSpecΓFunctor (R := R)).obj N ⧸
        LinearMap.range ((moduleSpecΓFunctor (R := R)).map f).hom) :=
  ((moduleSpecΓFunctor (R := R)).mapIso
    (affineFramedCokernelIso f eM eN)).symm ≪≫
      tildeCokernelSectionsIso ((moduleSpecΓFunctor (R := R)).map f)

/-- The original sheaf projection is exactly the quotient projection under
the comparison; no liftability assumption has been supplied. -/
@[reassoc]
theorem affineFramedCokernelSectionsIso_projection (f : M ⟶ N)
    (eM : (SheafOfModules.unit (Spec R).ringCatSheaf : (Spec R).Modules) ≅ M)
    (eN : (SheafOfModules.unit (Spec R).ringCatSheaf : (Spec R).Modules) ≅ N) :
    (moduleSpecΓFunctor (R := R)).map (cokernel.π f) ≫
      (affineFramedCokernelSectionsIso f eM eN).hom =
        ModuleCat.ofHom (LinearMap.range ((moduleSpecΓFunctor (R := R)).map f).hom).mkQ := by
  letI := isIso_fromTildeΓ_of_unitIso eM
  letI := isIso_fromTildeΓ_of_unitIso eN
  have hp : cokernel.π f ≫ (affineFramedCokernelIso f eM eN).inv =
      inv N.fromTildeΓ ≫
        cokernel.π ((tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f)) := by
    simp only [affineFramedCokernelIso, cokernel.mapIso_inv, asIso_inv, cokernel.π_desc]
  have ht : (moduleSpecΓFunctor (R := R)).map (inv N.fromTildeΓ) =
      (tilde.toTildeΓNatIso.app ((moduleSpecΓFunctor (R := R)).obj N)).hom := by
    apply (cancel_mono ((moduleSpecΓFunctor (R := R)).map N.fromTildeΓ)).1
    rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact ((tilde.adjunction (R := R)).right_triangle_components N).symm
  dsimp only [affineFramedCokernelSectionsIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv]
  rw [← Functor.map_comp_assoc, hp, Functor.map_comp, ht, Category.assoc]
  exact tildeCokernelSectionsIso_projection ((moduleSpecΓFunctor (R := R)).map f)

end VasiuICM

#print axioms VasiuICM.affineFramedCokernelSectionsIso
#print axioms VasiuICM.affineFramedCokernelSectionsIso_projection
