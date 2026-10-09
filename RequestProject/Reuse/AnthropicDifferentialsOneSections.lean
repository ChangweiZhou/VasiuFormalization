/-
Copyright 2026. Released under Apache-2.0.
New section-compatibility proof for the degree-one comparison selected from
anthropics/fermats-last-theorem at 6e837e75355538c7f80bab5b956861e86c4eacc2.
No new donor proof body is copied. See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicDifferentialsOne

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
universe u
noncomputable section

namespace AnthropicDifferentialsOne

theorem unit_natIso_hom (X : Scheme.{u}) (M : X.Modules) :
    (adj X).unit.app ((Scheme.Modules.presheafExteriorPower X 1).obj M.val) ≫
        (Scheme.Modules.toPresheafOfModules X).map ((natIso X).app M).hom =
      (Psh.iso M.val).hom := by
  change (adj X).unit.app _ ≫
      (Scheme.Modules.toPresheafOfModules X).map
        ((shf X).map (Psh.iso M.val).hom ≫ (adj X).counit.app M) = _
  have hn := (adj X).unit.naturality (Psh.iso M.val).hom
  simp only [Functor.id_map, Functor.comp_map] at hn
  have ht := (adj X).right_triangle_components M
  change (adj X).unit.app M.val ≫
    (Scheme.Modules.toPresheafOfModules X).map ((adj X).counit.app M) = 𝟙 M.val at ht
  rw [Functor.map_comp, ← Category.assoc, ← hn,
    Category.assoc, ht]
  ext U x
  rfl

theorem natIso_hom_app_unit (X : Scheme.{u}) (M : X.Modules) (U : X.Opens)
    (s : (⋀[Γ(X, U)]^1 (M.val.obj (op U)) : Type u)) :
    Scheme.Modules.Hom.app ((natIso X).app M).hom U
        ((((adj X).unit.app ((Scheme.Modules.presheafExteriorPower X 1).obj M.val)).app
          (op U)).hom s) = exteriorPower.oneEquiv Γ(X, U) (M.val.obj (op U)) s := by
  have h := congrArg (fun φ => (φ.app (op U)).hom s) (unit_natIso_hom X M)
  exact h

end AnthropicDifferentialsOne

namespace AlgebraicGeometry.Scheme.Hom

/-- The actual degree-one comparison sends the original top-form section
map to the Kähler section map. This requires no smoothness or chosen frame. -/
theorem topDifferentialsOneIso_hom_topToSections
    {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (U : X.Opens)
    (s : (⋀[Γ(X, U)]^1 (f.kaehlerPresheaf.obj (op U)) : Type u)) :
    (f.topDifferentialsOneIso).hom.app U (f.topToSections 1 U s) =
      f.kaehlerToSections U
        (exteriorPower.oneEquiv Γ(X, U) (f.kaehlerPresheaf.obj (op U)) s) := by
  change Scheme.Modules.Hom.app ((AnthropicDifferentialsOne.natIso X).app f.kaehler).hom U
      ((((AnthropicDifferentialsOne.adj X).unit.app
        ((Scheme.Modules.presheafExteriorPower X 1).obj f.kaehler.val)).app (op U)).hom
          (exteriorPower.map 1 (f.kaehlerToSectionsₗ U) s)) = _
  rw [AnthropicDifferentialsOne.natIso_hom_app_unit]
  exact LinearMap.congr_fun (exteriorPower.oneEquiv_naturality (f.kaehlerToSectionsₗ U)) s

end AlgebraicGeometry.Scheme.Hom
end
