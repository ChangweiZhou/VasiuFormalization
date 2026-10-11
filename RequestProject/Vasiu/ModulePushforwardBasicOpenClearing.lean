import RequestProject.Vasiu.ModuleSectionBasicOpenLocalization

/-! # Denominator clearing in the actual pushforward module

The preimage/basic-open equality is used through the literal presheaf transport.
The coefficients on the target are the original structural pullbacks.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
  (V : Y.Opens) (b : Γ(Y, V))

private theorem pushforward_basicOpen_numerator
    (hnum : ∀ x : Γ(M, X.basicOpen (f.app V b)), ∃ (n : ℕ) (y : Γ(M, f ⁻¹ᵁ V)),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op (f.app V b)) ^ n • x)
    (x : Γ((pushforward f).obj M, Y.basicOpen b)) :
    ∃ (n : ℕ) (y : Γ((pushforward f).obj M, V)),
      ((pushforward f).obj M).presheaf.map (homOfLE (Y.basicOpen_le b)).op y =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b) ^ n • x := by
  let i := homOfLE (Y.basicOpen_le b)
  let j : X.basicOpen (f.app V b) ⟶ f ⁻¹ᵁ Y.basicOpen b :=
    eqToHom (Scheme.preimage_basicOpen f b).symm
  have hres (y : Γ(M, f ⁻¹ᵁ V)) :
      M.presheaf.map j.op (M.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op y) =
        M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op y := by
    rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    congr 2
  have hcoeff : X.presheaf.map j.op
      (f.app (Y.basicOpen b) (Y.presheaf.map i.op b)) =
        X.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op (f.app V b) := by
    have h := ConcreteCategory.congr_hom (f.naturality i.op) b
    change f.app (Y.basicOpen b) (Y.presheaf.map i.op b) =
      X.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op (f.app V b) at h
    rw [h, ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
    congr 2
  obtain ⟨n, y, hy⟩ := hnum (M.presheaf.map j.op x)
  refine ⟨n, y, ?_⟩
  change M.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op y =
    HSMul.hSMul (α := Γ(X, f ⁻¹ᵁ Y.basicOpen b))
      (β := Γ(M, f ⁻¹ᵁ Y.basicOpen b))
      (f.app (Y.basicOpen b) ((Y.presheaf.map i.op b) ^ n)) x
  rw [map_pow]
  apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
  rw [hres, M.map_smul, map_pow, hcoeff]
  exact hy

private theorem pushforward_basicOpen_power_kernel
    (hker : ∀ x : Γ(M, f ⁻¹ᵁ V),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op x = 0 →
        ∃ n : ℕ, (f.app V b) ^ n • x = 0)
    (x : Γ((pushforward f).obj M, V))
    (hx : ((pushforward f).obj M).presheaf.map (homOfLE (Y.basicOpen_le b)).op x = 0) :
    ∃ n : ℕ, b ^ n • x = 0 := by
  let j : X.basicOpen (f.app V b) ⟶ f ⁻¹ᵁ Y.basicOpen b :=
    eqToHom (Scheme.preimage_basicOpen f b).symm
  have hz := congrArg (M.presheaf.map j.op) hx
  change M.presheaf.map j.op
    (M.presheaf.map ((TopologicalSpace.Opens.map f.base).map
      (homOfLE (Y.basicOpen_le b))).op x) = M.presheaf.map j.op 0 at hz
  rw [map_zero, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp] at hz
  have he : ((TopologicalSpace.Opens.map f.base).map
      (homOfLE (Y.basicOpen_le b))).op ≫ j.op =
      (homOfLE (X.basicOpen_le (f.app V b))).op := Subsingleton.elim _ _
  rw [he] at hz
  obtain ⟨n, hn⟩ := hker x hz
  refine ⟨n, ?_⟩
  change HSMul.hSMul (α := Γ(X, f ⁻¹ᵁ V)) (β := Γ(M, f ⁻¹ᵁ V))
    (f.app V (b ^ n)) x = 0
  rw [map_pow]
  exact hn

/-- Localization of the original pushforward restriction follows from the
actual two denominator-clearing assertions on its whole preimage. -/
theorem pushforward_basicOpenRestriction_isLocalizedModule
    (hnum : ∀ x : Γ(M, X.basicOpen (f.app V b)), ∃ (n : ℕ) (y : Γ(M, f ⁻¹ᵁ V)),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op (f.app V b)) ^ n • x)
    (hker : ∀ x : Γ(M, f ⁻¹ᵁ V),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op x = 0 →
        ∃ n : ℕ, (f.app V b) ^ n • x = 0) :
    letI : Module Γ(Y, V) Γ((pushforward f).obj M, Y.basicOpen b) :=
      Module.compHom _ (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
    IsLocalizedModule (Submonoid.powers b)
      (basicOpenSectionRestrictionLinear ((pushforward f).obj M) b) := by
  exact basicOpenSectionRestriction_isLocalizedModule ((pushforward f).obj M) b
    (pushforward_basicOpen_numerator f M V b hnum)
    (pushforward_basicOpen_power_kernel f M V b hker)

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.pushforward_basicOpenRestriction_isLocalizedModule
