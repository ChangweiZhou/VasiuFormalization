import RequestProject.Vasiu.ModuleTildeFromLocalizedSections

/-! Local affine module-map receiver. Only the SOURCE counit needs to be an
isomorphism; the native target counit exists for every target module sheaf.
Source counit invertibility is supplied by actual localized restrictions in
ModuleTildeFromLocalizedSections, not by an assumed sheaf trace. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

variable {R : CommRingCat.{u}} (M N : (Spec R).Modules) [IsIso M.fromTildeΓ]

def affineModuleHomOfSections
    (L : moduleSpecΓFunctor.obj M ⟶ moduleSpecΓFunctor.obj N) : M ⟶ N :=
  inv M.fromTildeΓ ≫ (tilde.functor R).map L ≫ N.fromTildeΓ

theorem affineModuleHomOfSections_counit
    (L : moduleSpecΓFunctor.obj M ⟶ moduleSpecΓFunctor.obj N) :
    M.fromTildeΓ ≫ affineModuleHomOfSections M N L =
      (tilde.functor R).map L ≫ N.fromTildeΓ := by
  simp only [affineModuleHomOfSections, IsIso.hom_inv_id_assoc]

theorem affineModuleHomOfSections_global
    (L : moduleSpecΓFunctor.obj M ⟶ moduleSpecΓFunctor.obj N) :
    moduleSpecΓFunctor.map (affineModuleHomOfSections M N L) = L := by
  have hm : moduleSpecΓFunctor.map (inv M.fromTildeΓ) =
      (tilde.toTildeΓNatIso (R := R)).hom.app (moduleSpecΓFunctor.obj M) := by
    apply (cancel_mono (moduleSpecΓFunctor.map M.fromTildeΓ)).mp
    rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact ((tilde.adjunction (R := R)).right_triangle_components M).symm
  simp only [affineModuleHomOfSections, Functor.map_comp, hm]
  rw [← Category.assoc]
  have hnat := (tilde.toTildeΓNatIso (R := R)).hom.naturality L
  change L ≫ (tilde.toTildeΓNatIso (R := R)).hom.app (moduleSpecΓFunctor.obj N) =
    (tilde.toTildeΓNatIso (R := R)).hom.app (moduleSpecΓFunctor.obj M) ≫
      moduleSpecΓFunctor.map ((tilde.functor R).map L) at hnat
  rw [← hnat, Category.assoc]
  have hn := (tilde.adjunction (R := R)).right_triangle_components N
  change (tilde.toTildeΓNatIso (R := R)).hom.app (moduleSpecΓFunctor.obj N) ≫
    moduleSpecΓFunctor.map N.fromTildeΓ = 𝟙 _ at hn
  rw [hn]
  change L ≫ 𝟙 (moduleSpecΓFunctor.obj N) = L
  exact Category.comp_id L

end VasiuICM

#print axioms VasiuICM.affineModuleHomOfSections
#print axioms VasiuICM.affineModuleHomOfSections_global
