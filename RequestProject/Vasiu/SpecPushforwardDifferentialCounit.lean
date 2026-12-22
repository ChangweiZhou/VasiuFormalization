import RequestProject.Vasiu.PushforwardDifferentialLocalization
import RequestProject.Vasiu.ModuleTildeFromLocalizedSections

/-! On the actual Spec R, the native R-module section restrictions localize
because the original global-section restrictions localize. The original
structural scalar action and actual basic opens are explicitly normalized.
This yields the canonical source counit for an actual affine pushforward of
original differentials, with no quasi-coherence or counit premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

/-- Scalar/open normalization from original section localization to the
native `modulesSpecToSheaf` restriction. -/
theorem specModule_basicRestriction_isLocalizedModule
    {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (h : ∀ a : Γ(Spec R, ⊤),
      letI : Module Γ(Spec R, ⊤) Γ(M, (Spec R).basicOpen a) :=
        Module.compHom _ ((Spec R).presheaf.map
          (homOfLE ((Spec R).basicOpen_le a)).op).hom
      IsLocalizedModule (Submonoid.powers a) (originalModuleBasicRestriction M a))
    (r : R) :
    IsLocalizedModule (Submonoid.powers r)
      (((modulesSpecToSheaf.obj M).presheaf.map
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).hom) := by
  let a : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv r
  have hclear (O : (Spec R).Opens) (hO : O ≤ ⊤)
      (he : (Spec R).basicOpen a = O) :
      (∀ x : Γ(M, O), ∃ (n : ℕ) (y : Γ(M, ⊤)),
        M.presheaf.map (homOfLE hO).op y =
          ((Spec R).presheaf.map (homOfLE hO).op a) ^ n • x) ∧
      (∀ x : Γ(M, ⊤), M.presheaf.map (homOfLE hO).op x = 0 →
        ∃ n : ℕ, a ^ n • x = 0) := by
    subst O
    letI : Module Γ(Spec R, ⊤) Γ(M, (Spec R).basicOpen a) :=
      Module.compHom _ ((Spec R).presheaf.map
        (homOfLE ((Spec R).basicOpen_le a)).op).hom
    letI : IsLocalizedModule (Submonoid.powers a)
        (originalModuleBasicRestriction M a) := h a
    constructor
    · intro x
      obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj
        (Submonoid.powers a) (originalModuleBasicRestriction M a) x
      refine ⟨n, y, ?_⟩
      change (Spec R).presheaf.map (homOfLE hO).op (a ^ n) • x =
        M.presheaf.map (homOfLE hO).op y at hy
      simpa only [map_pow] using! hy.symm
    · intro x hx
      have hz : originalModuleBasicRestriction M a x =
          originalModuleBasicRestriction M a 0 := by
        simpa only [map_zero] using! hx
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq
        (S := Submonoid.powers a) (f := originalModuleBasicRestriction M a) hz
      exact ⟨n, by simpa using! hn⟩
  obtain ⟨hnum, hker⟩ := hclear (PrimeSpectrum.basicOpen r) le_top
    (basicOpen_eq_of_affine r)
  have hcoeff : (Spec R).presheaf.map
      (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op a =
      algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen r) r := rfl
  constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (M.isUnit_algebraMap_end_of_le_basicOpen r le_rfl).pow n
  · intro x
    change Γ(M, PrimeSpectrum.basicOpen r) at x
    obtain ⟨n, y, hy⟩ := hnum x
    refine ⟨⟨y, ⟨r ^ n, n, rfl⟩⟩, ?_⟩
    change algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen r) (r ^ n) • x =
      M.presheaf.map (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op y
    rw [map_pow]
    simpa only [hcoeff] using! hy.symm
  · intro x y hxy
    change Γ(M, ⊤) at x y
    have hz : M.presheaf.map
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨n, hn⟩ := hker (x - y) hz
    refine ⟨⟨r ^ n, n, rfl⟩, ?_⟩
    change algebraMap R Γ(Spec R, ⊤) (r ^ n) • x =
      algebraMap R Γ(Spec R, ⊤) (r ^ n) • y
    rw [map_pow, ← sub_eq_zero, ← smul_sub]
    exact hn

/-- The source tilde counit for the actual affine pushforward of the original
differential sheaf is an isomorphism, with every localization input derived. -/
theorem pushforward_originalDifferential_isIso_fromTildeΓ
    {R : CommRingCat.{u}} {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ Spec R) [IsAffineHom g] :
    IsIso (((pushforward g).obj sX.kaehler).fromTildeΓ) := by
  apply isIso_fromTildeΓ_of_localized_restrictions
  intro r
  apply specModule_basicRestriction_isLocalizedModule
  intro a
  exact pushforward_originalDifferentialBasicRestriction_isLocalizedModule
    sX g ⊤ (isAffineOpen_top (Spec R)) a

end VasiuICM
#print axioms VasiuICM.specModule_basicRestriction_isLocalizedModule
#print axioms VasiuICM.pushforward_originalDifferential_isIso_fromTildeΓ
