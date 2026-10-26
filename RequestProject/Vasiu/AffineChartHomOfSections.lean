import RequestProject.Vasiu.AffineChartSectionsEquiv

/-! Lift an ORIGINAL affine-open section map, then descend the resulting
Spec-chart map along the canonical affine isomorphism. No differential sheaf
is replaced and no target counit invertibility is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

variable {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

/-- The literal Spec-chart morphism induced by an original section map. -/
def affineChartHomOfSections [IsIso ((M.restrict hU.fromSpec).fromTildeΓ)]
    (L : Γ(M,U) →ₗ[Γ(Y,U)] Γ(N,U)) :
    M.restrict hU.fromSpec ⟶ N.restrict hU.fromSpec :=
  affineModuleHomOfSections _ _ (ModuleCat.ofHom
    (X := moduleSpecΓFunctor.obj (M.restrict hU.fromSpec))
    (Y := moduleSpecΓFunctor.obj (N.restrict hU.fromSpec))
    ((affineChartSectionsEquiv N U hU).symm.toLinearMap.comp
      (L.comp (affineChartSectionsEquiv M U hU).toLinearMap)))

theorem affineChartHomOfSections_global
    [IsIso ((M.restrict hU.fromSpec).fromTildeΓ)]
    (L : Γ(M,U) →ₗ[Γ(Y,U)] Γ(N,U)) (s : Γ(M,U)) :
    affineChartSectionsEquiv N U hU
      (moduleSpecΓFunctor.map (affineChartHomOfSections M N U hU L)
        ((affineChartSectionsEquiv M U hU).symm s)) = L s := by
  rw [affineChartHomOfSections, affineModuleHomOfSections_global]
  exact (affineChartSectionsEquiv N U hU).apply_symm_apply
    (L ((affineChartSectionsEquiv M U hU)
      ((affineChartSectionsEquiv M U hU).symm s))) |>.trans (by
        rw [LinearEquiv.apply_symm_apply])

/-- Canonical comparison: the original open restriction equals the restriction
of its literal Spec-chart restriction along the affine isomorphism. -/
def affineChartRestrictionIso :
    M.restrict U.ι ≅ (M.restrict hU.fromSpec).restrict hU.isoSpec.hom := by
  letI : IsIso U.toSpecΓ := hU.isoSpec.isIso_hom
  exact ((restrictFunctorCongr hU.toSpecΓ_fromSpec.symm).app M) ≪≫
    ((restrictFunctorComp U.toSpecΓ hU.fromSpec).app M)

/-- Descend a literal Spec-chart morphism to the original open subscheme. -/
def affineChartHomToOpen
    (φ : M.restrict hU.fromSpec ⟶ N.restrict hU.fromSpec) :
    M.restrict U.ι ⟶ N.restrict U.ι :=
  (affineChartRestrictionIso M U hU).hom ≫
    (restrictFunctor hU.isoSpec.hom).map φ ≫
      (affineChartRestrictionIso N U hU).inv

def affineOpenHomOfSections [IsIso ((M.restrict hU.fromSpec).fromTildeΓ)]
    (L : Γ(M,U) →ₗ[Γ(Y,U)] Γ(N,U)) :
    M.restrict U.ι ⟶ N.restrict U.ι :=
  affineChartHomToOpen M N U hU (affineChartHomOfSections M N U hU L)

end VasiuICM
#print axioms VasiuICM.affineChartHomOfSections_global
#print axioms VasiuICM.affineOpenHomOfSections
