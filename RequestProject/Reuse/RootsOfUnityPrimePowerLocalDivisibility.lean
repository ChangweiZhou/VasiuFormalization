import RequestProject.Reuse.RootsOfUnityPowerTransitionNaturality
import RequestProject.Reuse.RootsOfUnityPowerLocalLift

/-! Finite flat local divisibility for the actual downward maps of the roots-of-unity tower. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Literal point action identifies the morphism before any geometric property is transferred. -/
private theorem rootsUnity_geometry_of_power_action (N m n : ℕ)
    [NeZero N] [NeZero m] [NeZero n] (hN : N = m * n)
    (f : (rootsUnityCommGroupScheme R N).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj)
    (hf : ∀ (Y : Over (Spec (CommRingCat.of R)))
      (a : Y ⟶ (rootsUnityCommGroupScheme R N).overObj),
      (rootsUnitySchemePointEquiv R n Y (a ≫ f)).val.val =
        (rootsUnitySchemePointEquiv R N Y a).val.val ^ m) :
    IsFinite f.left ∧ Flat f.left ∧ Surjective f.left ∧ LocallyOfFinitePresentation f.left := by
  subst N
  have heq : f = rootsUnityPowerMapOver R m n := by
    let Y := (rootsUnityCommGroupScheme R (m * n)).overObj
    apply (rootsUnitySchemePointEquiv R n Y).injective
    apply rootsOfUnity.coe_injective
    dsimp only
    have h₁ := hf Y (𝟙 Y)
    have h₂ := rootsUnityPowerMap_point_value R m n Y (𝟙 Y)
    rw [Category.id_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  subst f
  exact rootsUnityPowerMap_finite_flat_surjective_lfp R m n (NeZero.ne m)

/-- The exact downward tower map, not a separately selected power map, is a finite flat cover. -/
theorem rootsUnityPrimePowerDown_geometry (p : ℕ) [NeZero p] (r : ℕ) :
    IsFinite (rootsUnityPrimePowerDown R p r).left ∧
    Flat (rootsUnityPrimePowerDown R p r).left ∧
    Surjective (rootsUnityPrimePowerDown R p r).left ∧
    LocallyOfFinitePresentation (rootsUnityPrimePowerDown R p r).left := by
  exact rootsUnity_geometry_of_power_action R (p ^ (r + 1)) p (p ^ r) (pow_succ' p r)
    (rootsUnityPrimePowerDown R p r) (rootsUnityPrimePowerDown_point_value R p r)

/-- Every point of the actual nth stage acquires a preimage at stage n+1 on a literal finite flat cover. -/
theorem rootsUnityPrimePowerDown_exists_local_lift (p : ℕ) [NeZero p] (r : ℕ)
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ ((rootsUnityPrimePowerTower R p).stage r).overObj) :
    ∃ (Z : Over (Spec (CommRingCat.of R))) (c : Z ⟶ Y)
      (b : Z ⟶ ((rootsUnityPrimePowerTower R p).stage (r + 1)).overObj),
      IsFinite c.left ∧ Flat c.left ∧ Surjective c.left ∧ LocallyOfFinitePresentation c.left ∧
      Presieve.singleton c.left ∈
        Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) Y.left ∧
      b ≫ rootsUnityPrimePowerDown R p r = c ≫ a := by
  let f := rootsUnityPrimePowerDown R p r
  let Z : Over (Spec (CommRingCat.of R)) :=
    Over.mk (pullback.snd f.left a.left ≫ Y.hom)
  let c : Z ⟶ Y := Over.homMk (pullback.snd f.left a.left) rfl
  let b : Z ⟶ ((rootsUnityPrimePowerTower R p).stage (r + 1)).overObj :=
    Over.homMk (pullback.fst f.left a.left) (by
      change pullback.fst f.left a.left ≫
          ((rootsUnityPrimePowerTower R p).stage (r + 1)).hom =
        pullback.snd f.left a.left ≫ Y.hom
      have hw : f.left ≫ ((rootsUnityPrimePowerTower R p).stage r).hom =
          ((rootsUnityPrimePowerTower R p).stage (r + 1)).hom := Over.w f
      rw [← hw, ← Category.assoc, pullback.condition, Category.assoc]
      exact congrArg (fun q => pullback.snd f.left a.left ≫ q) (Over.w a))
  obtain ⟨hfin, hflat, hsurj, hlfp⟩ := rootsUnityPrimePowerDown_geometry R p r
  letI : IsFinite f.left := hfin
  letI : Flat f.left := hflat
  letI : Surjective f.left := hsurj
  letI : LocallyOfFinitePresentation f.left := hlfp
  have hcfin : IsFinite c.left := inferInstanceAs (IsFinite (pullback.snd f.left a.left))
  have hcflat : Flat c.left := inferInstanceAs (Flat (pullback.snd f.left a.left))
  have hcsurj : Surjective c.left := inferInstanceAs (Surjective (pullback.snd f.left a.left))
  have hclfp : LocallyOfFinitePresentation c.left :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd f.left a.left))
  refine ⟨Z, c, b, hcfin, hcflat, hcsurj, hclfp, ?_, ?_⟩
  · apply (Scheme.singleton_mem_precoverage_iff _ _).mpr
    exact ⟨hcsurj.surj, hcflat, hclfp⟩
  · apply Over.OverMorphism.ext
    exact pullback.condition
end VasiuICM
