import RequestProject.Reuse.RootsOfUnityPowerCommGroupSheaf
import RequestProject.Reuse.RootsOfUnityPrimePowerTower

/-! Literal power maps commute with inclusions and the concrete prime-power tower transitions. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The coordinate power and inclusion homomorphisms commute on the literal root generator. -/
theorem rootsUnityPowerAlgHom_inclusion_naturality (m : ℕ) {a b : ℕ} (hab : a ∣ b) :
    (rootsUnityInclusionAlgHom R (mul_dvd_mul_left m hab)).comp
      (rootsUnityPowerAlgHom R m b) =
    (rootsUnityPowerAlgHom R m a).comp (rootsUnityInclusionAlgHom R hab) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, rootsUnityPowerAlgHom_root,
    rootsUnityInclusionAlgHom_root, map_pow]

/-- The actual over-base power morphisms commute with every divisibility inclusion. -/
theorem rootsUnityPowerMapOver_inclusion_naturality (m : ℕ) {a b : ℕ}
    [NeZero m] [NeZero a] [NeZero b] (hab : a ∣ b) :
    rootsUnityInclusionOver R (mul_dvd_mul_left m hab) ≫ rootsUnityPowerMapOver R m b =
      rootsUnityPowerMapOver R m a ≫ rootsUnityInclusionOver R hab := by
  let Y := (rootsUnityCommGroupScheme R (m * a)).overObj
  apply (rootsUnitySchemePointEquiv R b Y).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  rw [rootsUnityPowerMap_point_value, rootsUnityInclusion_point_value]
  have hi := rootsUnityInclusion_point_value R (mul_dvd_mul_left m hab) Y (𝟙 Y)
  rw [Category.id_comp] at hi
  rw [hi]
  have hp := rootsUnityPowerMap_point_value R m a Y (𝟙 Y)
  rw [Category.id_comp] at hp
  exact hp.symm

/-- The same square remains literal after the already fixed left-exact sheafification. -/
theorem rootsUnityPowerSheaf_inclusion_naturality (m : ℕ) {a b : ℕ}
    [NeZero m] [NeZero a] [NeZero b] (hab : a ∣ b) :
    let F := (rootsUnityLeftExactSheafification R).1
    F.map (rootsUnityInclusionOver R (mul_dvd_mul_left m hab)) ≫
        F.map (rootsUnityPowerMapOver R m b) =
      F.map (rootsUnityPowerMapOver R m a) ≫ F.map (rootsUnityInclusionOver R hab) := by
  dsimp only
  rw [← Functor.map_comp, ← Functor.map_comp,
    rootsUnityPowerMapOver_inclusion_naturality R m hab]

/-- Transport the exponent before constructing its morphism and native group certificate. -/
private def rootsUnityPowerOverTransport (N m n : ℕ)
    [NeZero N] [NeZero m] [NeZero n] (hN : N = m * n) :
    (rootsUnityCommGroupScheme R N).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj := by
  subst N
  exact rootsUnityPowerMapOver R m n

private theorem rootsUnityPowerOverTransport_self (m n : ℕ) [NeZero m] [NeZero n] :
    rootsUnityPowerOverTransport R (m * n) m n rfl = rootsUnityPowerMapOver R m n := rfl

private theorem rootsUnityPowerOverTransport_point_value (N m n : ℕ)
    [NeZero N] [NeZero m] [NeZero n] (hN : N = m * n)
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R N).overObj) :
    (rootsUnitySchemePointEquiv R n Y
      (a ≫ rootsUnityPowerOverTransport R N m n hN)).val.val =
      (rootsUnitySchemePointEquiv R N Y a).val.val ^ m := by
  subst N
  exact rootsUnityPowerMap_point_value R m n Y a

private theorem rootsUnityPowerOverTransport_isMonHom (N m n : ℕ)
    [NeZero N] [NeZero m] [NeZero n] (hN : N = m * n) :
    IsMonHom (rootsUnityPowerOverTransport R N m n hN) := by
  subst N
  exact rootsUnityPowerMapOver_isMonHom R m n

private theorem rootsUnityPowerOverTransport_naturality (m a b A B : ℕ)
    [NeZero m] [NeZero a] [NeZero b] [NeZero A] [NeZero B]
    (hab : a ∣ b) (hAB : A ∣ B) (hA : A = m * a) (hB : B = m * b) :
    rootsUnityInclusionOver R hAB ≫ rootsUnityPowerOverTransport R B m b hB =
      rootsUnityPowerOverTransport R A m a hA ≫ rootsUnityInclusionOver R hab := by
  subst A
  subst B
  exact rootsUnityPowerMapOver_inclusion_naturality R m hab

/-- The actual downward p-power map between consecutive stages of the existing tower. -/
def rootsUnityPrimePowerDown (p : ℕ) [NeZero p] (r : ℕ) :
    ((rootsUnityPrimePowerTower R p).stage (r + 1)).overObj ⟶
      ((rootsUnityPrimePowerTower R p).stage r).overObj := by
  exact rootsUnityPowerOverTransport R (p ^ (r + 1)) p (p ^ r) (pow_succ' p r)

/-- The downward map preserves the original stage group structures. -/
theorem rootsUnityPrimePowerDown_isMonHom (p : ℕ) [NeZero p] (r : ℕ) :
    IsMonHom (rootsUnityPrimePowerDown R p r) := by
  exact rootsUnityPowerOverTransport_isMonHom R (p ^ (r + 1)) p (p ^ r) (pow_succ' p r)

/-- The downward p-power maps form a compatible morphism of the actual stage systems. -/
theorem rootsUnityPrimePowerDown_transition (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerTower_transitionOver R p (r + 1) ≫
        rootsUnityPrimePowerDown R p (r + 1) =
      rootsUnityPrimePowerDown R p r ≫ rootsUnityPrimePowerTower_transitionOver R p r := by
  exact rootsUnityPowerOverTransport_naturality R p (p ^ r) (p ^ (r + 1))
    (p ^ (r + 1)) (p ^ ((r + 1) + 1))
    (Nat.pow_dvd_pow p r.le_succ) (Nat.pow_dvd_pow p (r + 1).le_succ)
    (pow_succ' p r) (pow_succ' p (r + 1))

/-- The repaired implementation retains the literal pth-power action on every test scheme. -/
theorem rootsUnityPrimePowerDown_point_value (p : ℕ) [NeZero p] (r : ℕ)
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ ((rootsUnityPrimePowerTower R p).stage (r + 1)).overObj) :
    (rootsUnitySchemePointEquiv R (p ^ r) Y (a ≫ rootsUnityPrimePowerDown R p r)).val.val =
      (rootsUnitySchemePointEquiv R (p ^ (r + 1)) Y a).val.val ^ p := by
  exact rootsUnityPowerOverTransport_point_value R (p ^ (r + 1)) p (p ^ r)
    (pow_succ' p r) Y a
end VasiuICM
