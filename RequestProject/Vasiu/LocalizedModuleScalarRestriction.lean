import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! # Localization at a pulled-back coefficient

Localization at the image of a base coefficient remains localization at that
coefficient after restricting scalars. The same underlying module map is used.
-/

noncomputable section
universe u v w x

namespace VasiuICM

variable {B : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing B] [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] (φ : B →+* R)

theorem localizedModule_restrictScalars_powers
    (b : B) (g : M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers (φ b)) g] :
    letI : Algebra B R := φ.toAlgebra
    letI : Module B M := Module.compHom M φ
    letI : Module B N := Module.compHom N φ
    letI : IsScalarTower B R M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : IsScalarTower B R N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    IsLocalizedModule (Submonoid.powers b) (g.restrictScalars B)  := by
  letI : Algebra B R := φ.toAlgebra
  letI : Module B M := Module.compHom M φ
  letI : Module B N := Module.compHom N φ
  letI : IsScalarTower B R M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B R N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  constructor
  · rintro ⟨_, k, rfl⟩
    apply (Module.End.isUnit_iff _).mpr
    have h := (Module.End.isUnit_iff _).mp
      (IsLocalizedModule.map_units (S := Submonoid.powers (φ b)) g ⟨(φ b) ^ k, k, rfl⟩)
    change Function.Bijective (fun z : N => (φ b) ^ k • z) at h
    change Function.Bijective (fun z : N => φ (b ^ k) • z)
    rw [map_pow]
    exact h
  · intro z
    obtain ⟨⟨m, c⟩, hc⟩ := IsLocalizedModule.surj (Submonoid.powers (φ b)) g z
    obtain ⟨k, hk⟩ := c.property
    change (φ b) ^ k = (c : R) at hk
    refine ⟨⟨m, ⟨b ^ k, k, rfl⟩⟩, ?_⟩
    change φ (b ^ k) • z = g m
    rw [map_pow, hk]
    exact hc
  · intro m m' h
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (φ b)) (f := g) h
    obtain ⟨k, hk⟩ := c.property
    change (φ b) ^ k = (c : R) at hk
    refine ⟨⟨b ^ k, k, rfl⟩, ?_⟩
    change φ (b ^ k) • m = φ (b ^ k) • m'
    rw [map_pow, hk]
    exact hc

end VasiuICM

#print axioms VasiuICM.localizedModule_restrictScalars_powers
