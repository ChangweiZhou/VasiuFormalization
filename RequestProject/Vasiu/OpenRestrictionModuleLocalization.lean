import RequestProject.Vasiu.PushforwardDifferentialLocalization

/-! Actual module restriction along an open immersion preserves basic-open
localization. The ring action is the inverse native appIso, and the open and
coefficient comparisons are native image_basicOpen/appIso_inv_naturality.
No identification of differentials of different structure morphisms occurs. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

section RestrictClearing
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (U : X.Opens) (a : Γ(X,U))

private theorem restrict_basicOpen_numerator
    (hnum : ∀ x : Γ(M, Y.basicOpen ((f.appIso U).inv a)),
      ∃ (n : ℕ) (y : Γ(M, f ''ᵁ U)),
      M.presheaf.map (homOfLE (Y.basicOpen_le ((f.appIso U).inv a))).op y =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le ((f.appIso U).inv a))).op
          ((f.appIso U).inv a)) ^ n • x)
    (x : Γ(M.restrict f, X.basicOpen a)) :
    ∃ (n : ℕ) (y : Γ(M.restrict f,U)),
      (M.restrict f).presheaf.map (homOfLE (X.basicOpen_le a)).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le a)).op a) ^ n • x := by
  let b := (f.appIso U).inv a
  let i := homOfLE (X.basicOpen_le a)
  let j : Y.basicOpen b ⟶ f ''ᵁ X.basicOpen a :=
    eqToHom (Scheme.image_basicOpen f a).symm
  have hres (y : Γ(M, f ''ᵁ U)) :
      M.presheaf.map j.op (M.presheaf.map (f.opensFunctor.map i).op y) =
        M.presheaf.map (homOfLE (Y.basicOpen_le b)).op y := by
    rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    congr 2
  have hcoeff : Y.presheaf.map j.op
      ((f.appIso (X.basicOpen a)).inv (X.presheaf.map i.op a)) =
        Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b := by
    have h := ConcreteCategory.congr_hom (f.appIso_inv_naturality i.op) a
    change (f.appIso (X.basicOpen a)).inv (X.presheaf.map i.op a) =
      Y.presheaf.map (f.opensFunctor.map i).op b at h
    rw [h, ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]
    congr 2
  obtain ⟨n, y, hy⟩ := hnum (M.presheaf.map j.op x)
  refine ⟨n, y, ?_⟩
  change M.presheaf.map (f.opensFunctor.map i).op y =
    HSMul.hSMul (α := Γ(Y, f ''ᵁ X.basicOpen a))
      (β := Γ(M, f ''ᵁ X.basicOpen a))
      ((f.appIso (X.basicOpen a)).inv ((X.presheaf.map i.op a) ^ n)) x
  rw [map_pow]
  apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
  rw [hres, M.map_smul, map_pow, hcoeff]
  exact hy

private theorem restrict_basicOpen_power_kernel
    (hker : ∀ x : Γ(M, f ''ᵁ U),
      M.presheaf.map (homOfLE (Y.basicOpen_le ((f.appIso U).inv a))).op x = 0 →
        ∃ n : ℕ, ((f.appIso U).inv a) ^ n • x = 0)
    (x : Γ(M.restrict f,U))
    (hx : (M.restrict f).presheaf.map (homOfLE (X.basicOpen_le a)).op x = 0) :
    ∃ n : ℕ, a ^ n • x = 0 := by
  let b := (f.appIso U).inv a
  let j : Y.basicOpen b ⟶ f ''ᵁ X.basicOpen a :=
    eqToHom (Scheme.image_basicOpen f a).symm
  have hz := congrArg (M.presheaf.map j.op) hx
  change M.presheaf.map j.op
    (M.presheaf.map (f.opensFunctor.map (homOfLE (X.basicOpen_le a))).op x) =
      M.presheaf.map j.op 0 at hz
  rw [map_zero, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp] at hz
  have he : (f.opensFunctor.map (homOfLE (X.basicOpen_le a))).op ≫ j.op =
      (homOfLE (Y.basicOpen_le b)).op := Subsingleton.elim _ _
  rw [he] at hz
  obtain ⟨n, hn⟩ := hker x hz
  refine ⟨n, ?_⟩
  change HSMul.hSMul (α := Γ(Y, f ''ᵁ U)) (β := Γ(M,f ''ᵁ U))
    ((f.appIso U).inv (a ^ n)) x = 0
  rw [map_pow]
  exact hn

/-- The actual basic-open restriction of the restricted module localizes,
from localization of the original module on the actual image open. -/
theorem restrict_basicRestriction_isLocalizedModule
    (h : let b := (f.appIso U).inv a
      letI : Module Γ(Y,f ''ᵁ U) Γ(M,Y.basicOpen b) :=
        Module.compHom _ (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
      IsLocalizedModule (Submonoid.powers b) (originalModuleBasicRestriction M b)) :
    letI : Module Γ(X,U) Γ(M.restrict f,X.basicOpen a) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
    IsLocalizedModule (Submonoid.powers a)
      (originalModuleBasicRestriction (M.restrict f) a) := by
  let b := (f.appIso U).inv a
  letI : Module Γ(Y,f ''ᵁ U) Γ(M,Y.basicOpen b) :=
    Module.compHom _ (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
  letI : IsLocalizedModule (Submonoid.powers b) (originalModuleBasicRestriction M b) := h
  apply moduleBasicRestriction_isLocalizedModule_of_clearing (M.restrict f) a
  · apply restrict_basicOpen_numerator f M U a
    intro x
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj
      (Submonoid.powers b) (originalModuleBasicRestriction M b) x
    refine ⟨n, y, ?_⟩
    change Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op (b ^ n) • x =
      M.presheaf.map (homOfLE (Y.basicOpen_le b)).op y at hy
    simpa only [map_pow] using! hy.symm
  · apply restrict_basicOpen_power_kernel f M U a
    intro x hx
    have hz : originalModuleBasicRestriction M b x =
        originalModuleBasicRestriction M b 0 := by
      simpa only [map_zero] using! hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers b) (f := originalModuleBasicRestriction M b) hz
    exact ⟨n, by simpa using! hn⟩

end RestrictClearing
end VasiuICM
#print axioms VasiuICM.restrict_basicRestriction_isLocalizedModule
