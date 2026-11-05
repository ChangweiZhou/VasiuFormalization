import RequestProject.Reuse.RootsOfUnityPowerTransitionNaturality
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry Polynomial VasiuICM
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R]
example (m : ℕ) {a b : ℕ} (hab : a ∣ b) :
    (rootsUnityInclusionAlgHom R (mul_dvd_mul_left m hab)).comp
      (rootsUnityPowerAlgHom R m b) =
    (rootsUnityPowerAlgHom R m a).comp (rootsUnityInclusionAlgHom R hab) := by
  exact VasiuICM.rootsUnityPowerAlgHom_inclusion_naturality R m hab

example (m : ℕ) {a b : ℕ}
    [NeZero m] [NeZero a] [NeZero b] (hab : a ∣ b) :
    rootsUnityInclusionOver R (mul_dvd_mul_left m hab) ≫ rootsUnityPowerMapOver R m b =
      rootsUnityPowerMapOver R m a ≫ rootsUnityInclusionOver R hab := by
  exact VasiuICM.rootsUnityPowerMapOver_inclusion_naturality R m hab

example (m : ℕ) {a b : ℕ}
    [NeZero m] [NeZero a] [NeZero b] (hab : a ∣ b) :
    let F := (rootsUnityLeftExactSheafification R).1
    F.map (rootsUnityInclusionOver R (mul_dvd_mul_left m hab)) ≫
        F.map (rootsUnityPowerMapOver R m b) =
      F.map (rootsUnityPowerMapOver R m a) ≫ F.map (rootsUnityInclusionOver R hab) := by
  exact VasiuICM.rootsUnityPowerSheaf_inclusion_naturality R m hab

example (p : ℕ) [NeZero p] (r : ℕ) :
    ((rootsUnityPrimePowerTower R p).stage (r + 1)).overObj ⟶
      ((rootsUnityPrimePowerTower R p).stage r).overObj := by
  exact VasiuICM.rootsUnityPrimePowerDown R p r

example (p : ℕ) [NeZero p] (r : ℕ) :
    IsMonHom (rootsUnityPrimePowerDown R p r) := by
  exact VasiuICM.rootsUnityPrimePowerDown_isMonHom R p r

example (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerTower_transitionOver R p (r + 1) ≫
        rootsUnityPrimePowerDown R p (r + 1) =
      rootsUnityPrimePowerDown R p r ≫ rootsUnityPrimePowerTower_transitionOver R p r := by
  exact VasiuICM.rootsUnityPrimePowerDown_transition R p r

