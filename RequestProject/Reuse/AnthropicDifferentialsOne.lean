/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_one_iso_id.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 0eca481d780083679f43dde0a989fed64777142c.
Modified 2026-10-09: narrowed imports to the selected local source closure.
Removed P2M namespace/export packaging, retained proof bodies, and exposed
the immediate topDifferentials 1 comparison as topDifferentialsOneIso.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicKaehlerModule

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace AnthropicDifferentialsOne
namespace Psh

open PresheafOfModules

variable {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

noncomputable def appIso (P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (X : Cᵒᵖ) :
    (exteriorPower 1 P).obj X ≅ P.obj X :=
  (exteriorPower.oneEquiv (R.obj X) (P.obj X)).toModuleIso

lemma appIso_hom_ιMulti (P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (X : Cᵒᵖ)
    (m : Fin 1 → P.obj X) :
    (appIso P X).hom (show (exteriorPower 1 P).obj X from exteriorPower.ιMulti (R.obj X) 1 m) = m 0 :=
  exteriorPower.oneEquiv_ιMulti (R := R.obj X) m

lemma exists_eq_ιMulti (P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (X : Cᵒᵖ)
    (x : (exteriorPower 1 P).obj X) :
    ∃ m : P.obj X, x = (show (exteriorPower 1 P).obj X from exteriorPower.ιMulti (R.obj X) 1 (fun _ => m)) :=
  ⟨exteriorPower.oneEquiv (R.obj X) (P.obj X) x, by
    rw [← exteriorPower.oneEquiv_symm_apply]
    exact ((exteriorPower.oneEquiv (R.obj X) (P.obj X)).symm_apply_apply _).symm⟩

lemma appIso_hom_map (P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (exteriorPower 1 P).obj X) :
    (appIso P Y).hom ((exteriorPower 1 P).map f x) = P.map f ((appIso P X).hom x) := by
  obtain ⟨m, rfl⟩ := exists_eq_ιMulti P X x
  rw [exteriorPower_map_ιMulti, appIso_hom_ιMulti, appIso_hom_ιMulti]

lemma appIso_hom_app {P Q : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (φ : P ⟶ Q) (X : Cᵒᵖ)
    (x : (exteriorPower 1 P).obj X) :
    (appIso Q X).hom ((exteriorPowerMap 1 φ).app X x) = φ.app X ((appIso P X).hom x) := by
  obtain ⟨m, rfl⟩ := exists_eq_ιMulti P X x
  rw [appIso_hom_ιMulti]
  have h := exteriorPowerMap_app_ιMulti 1 φ X (fun _ => m)
  have h' := appIso_hom_ιMulti Q X (fun _ => φ.app X m)
  exact (congrArg (appIso Q X).hom h).trans h'

noncomputable def iso (P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) :
    exteriorPower 1 P ≅ P :=
  isoMk (appIso P) (fun X Y f => by
    ext x
    exact appIso_hom_map P f x)

noncomputable def natIso (R : Cᵒᵖ ⥤ CommRingCat.{u}) : exteriorPowerFunctor R 1 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P => iso P) (fun {P Q} φ => by
    ext X x
    exact appIso_hom_app φ X x)

end Psh

variable (X : Scheme.{u})

noncomputable abbrev shf : X.PresheafOfModules ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)

noncomputable abbrev adj : shf X ⊣ Scheme.Modules.toPresheafOfModules X :=
  PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)

noncomputable def natIso : Scheme.Modules.exteriorPower X 1 ≅ 𝟭 X.Modules :=
  Functor.isoWhiskerLeft (Scheme.Modules.toPresheafOfModules X)
      (Functor.isoWhiskerRight (Psh.natIso X.sheaf.val) (shf X) ≪≫ (shf X).leftUnitor) ≪≫
    asIso (adj X).counit

end AnthropicDifferentialsOne

theorem AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_one_iso_id (X : Scheme.{u}) :
    Nonempty (Scheme.Modules.exteriorPower X 1 ≅ 𝟭 X.Modules) :=
  ⟨AnthropicDifferentialsOne.natIso X⟩

/-- Degree-one top differentials are the actual relative Kähler module.
This comparison needs neither smoothness nor a chosen frame. -/
noncomputable def AlgebraicGeometry.Scheme.Hom.topDifferentialsOneIso
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) :
    f.topDifferentials 1 ≅ f.kaehler :=
  (AnthropicDifferentialsOne.natIso X).app f.kaehler

