import RequestProject.Reuse.RootsOfUnityPowerTransitionNaturality
noncomputable section
universe uReadback
open CategoryTheory AlgebraicGeometry VasiuICM
variable (R : Type uReadback) [CommRing R]
example (p : ℕ) [NeZero p] (r : ℕ)
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ ((rootsUnityPrimePowerTower R p).stage (r + 1)).overObj) :
    (rootsUnitySchemePointEquiv R (p ^ r) Y (a ≫ rootsUnityPrimePowerDown R p r)).val.val =
      (rootsUnitySchemePointEquiv R (p ^ (r + 1)) Y a).val.val ^ p := by
  exact VasiuICM.rootsUnityPrimePowerDown_point_value R p r Y a
