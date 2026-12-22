import RequestProject.Crystalline.IntrinsicDrinfeldBasisGalois
import RequestProject.Vasiu.StandardModularUniversalDrinfeldLimitPoints

/-! # Full original markings fix prime-power geometric torsion

A point of the existing full-level limit supplies a genuine rational basis at
each invertible level. Every automorphism of the extension field fixes the
corresponding geometric torsion, in the exact scheme-point form used by NOS.
The multiplier-one case is the original identity section.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
variable {K Ω : Type} [Field K] [Field Ω]
  [Algebra (CoordinateRing R) K] [Algebra K Ω]
  [Algebra (CoordinateRing R) Ω] [IsScalarTower (CoordinateRing R) K Ω]

/-- Every original geometric torsion point at an indexed level is fixed by
all automorphisms over the field carrying the full marking. -/
theorem universalDrinfeldLimitPoint_torsion_fixed
    (f : UniversalDrinfeldLimitPoint R K) (i : UnitDrinfeldLevel R)
    (σ : Ω ≃ₐ[K] Ω)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) Ω)))
      (universalAbelianScheme R).toCommGroupSchemeOver.hom)
    (hx : (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.IsTorsionPoint
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) Ω))) i.val x) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x.1 = x.1 :=
  (universalAbelianScheme R).toCommGroupSchemeOver.torsion_fixed_of_rational_drinfeldBasis_algEquiv
    ((universalDrinfeldLimitPointEquiv R K f).1 i) σ x hx

/-- The positive powers of every invertible multiplier at least two occur in
the original level index. -/
def powerUnitDrinfeldLevel (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hunit : IsUnit (ℓ : CoordinateRing R)) (v : ℕ) : UnitDrinfeldLevel R where
  val := ℓ ^ (v + 1)
  two_le := by
    apply hℓ.trans
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left ℓ (pow_pos (by omega) v)
  isUnit := by simpa only [Nat.cast_pow] using! hunit.pow (v + 1)

/-- The full marking gives the donor NOS fixation premise for every power,
including exponent zero. This is stronger than inertia fixation. -/
theorem universalDrinfeldLimitPoint_power_torsion_fixed
    (f : UniversalDrinfeldLimitPoint R K) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hunit : IsUnit (ℓ : CoordinateRing R)) (σ : Ω ≃ₐ[K] Ω) (v : ℕ)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) Ω)))
      (universalAbelianScheme R).toCommGroupSchemeOver.hom)
    (hx : (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.IsTorsionPoint
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) Ω))) (ℓ ^ v) x) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x.1 = x.1 := by
  cases v with
  | zero =>
      let G := (universalAbelianScheme R).toCommGroupSchemeOver
      have hxone : x = G.toAnthropicRelativeGroupLaw.one _ :=
        (G.toAnthropicRelativeGroupLaw.isTorsionPoint_one_iff _ x).mp (by simpa using! hx)
      rw [hxone]
      exact congrArg Subtype.val (G.toAnthropicRelativeGroupLaw.one_natural _ _
        (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)))
        (VasiuICM.CommGroupSchemeOver.algebraSpecMap_over
          (σ.restrictScalars (CoordinateRing R)).toAlgHom))
  | succ v =>
      exact universalDrinfeldLimitPoint_torsion_fixed R f
        (powerUnitDrinfeldLevel R ℓ hℓ hunit v) σ x hx

end VasiuICM.StandardModularUniversalProjectiveCurve
