import RequestProject.Reuse.RootsOfUnityPrimePowerLocalDivisibility
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry VasiuICM
variable (R : Type uConsumer) [CommRing R]
example (p : ℕ) [NeZero p] (r : ℕ) :
    IsFinite (rootsUnityPrimePowerDown R p r).left ∧
    Flat (rootsUnityPrimePowerDown R p r).left ∧
    Surjective (rootsUnityPrimePowerDown R p r).left ∧
    LocallyOfFinitePresentation (rootsUnityPrimePowerDown R p r).left := by
  exact VasiuICM.rootsUnityPrimePowerDown_geometry R p r

example (p : ℕ) [NeZero p] (r : ℕ)
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ ((rootsUnityPrimePowerTower R p).stage r).overObj) :
    ∃ (Z : Over (Spec (CommRingCat.of R))) (c : Z ⟶ Y)
      (b : Z ⟶ ((rootsUnityPrimePowerTower R p).stage (r + 1)).overObj),
      IsFinite c.left ∧ Flat c.left ∧ Surjective c.left ∧ LocallyOfFinitePresentation c.left ∧
      Presieve.singleton c.left ∈
        Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) Y.left ∧
      b ≫ rootsUnityPrimePowerDown R p r = c ≫ a := by
  exact VasiuICM.rootsUnityPrimePowerDown_exists_local_lift R p r Y a

