import RequestProject.Crystalline.IntrinsicDrinfeldBasisGaloisBaseChange
import RequestProject.Vasiu.StandardModularUniversalDrinfeldInertia

/-! # The original generic group satisfies the torsion-fixation input of NOS

The carrier is the actual pullback of the original universal group scheme to
the field carrying its full marking. Multiplication and identity are retained.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [Algebra (CoordinateRing R) K]

def universalDrinfeldGenericGroup : VasiuICM.CommGroupSchemeOver (Spec (CommRingCat.of K)) :=
  (universalAbelianScheme R).toCommGroupSchemeOver.baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))

variable {K}
variable {Ω : Type} [Field Ω] [Algebra K Ω]
  [Algebra (CoordinateRing R) Ω] [IsScalarTower (CoordinateRing R) K Ω]

/-- Indexed torsion on the actual generic-fibre carrier is fixed under every
field automorphism over the original rational full marking. -/
theorem universalDrinfeldGenericGroup_torsion_fixed
    (f : UniversalDrinfeldLimitPoint R K) (i : UnitDrinfeldLevel R)
    (σ : Ω ≃ₐ[K] Ω)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
      (universalDrinfeldGenericGroup R K).hom)
    (hx : (universalDrinfeldGenericGroup R K).toAnthropicRelativeGroupLaw.IsTorsionPoint
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) i.val x) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x.1 = x.1 :=
  (universalAbelianScheme R).toCommGroupSchemeOver.baseChange_torsion_fixed_of_rational_drinfeldBasis
    ((universalDrinfeldLimitPointEquiv R K f).1 i) (IsScalarTower.toAlgHom _ K Ω)
    (σ.restrictScalars (CoordinateRing R)).toAlgHom (by ext a; exact σ.commutes a) x hx

/-- The exact all-powers scheme-point premise of NOS on the literal generic
carrier, proved for all automorphisms and hence for every inertia subgroup. -/
theorem universalDrinfeldGenericGroup_power_torsion_fixed
    (f : UniversalDrinfeldLimitPoint R K) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hunit : IsUnit (ℓ : CoordinateRing R)) (σ : Ω ≃ₐ[K] Ω) (v : ℕ)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
      (universalDrinfeldGenericGroup R K).hom)
    (hx : (universalDrinfeldGenericGroup R K).toAnthropicRelativeGroupLaw.IsTorsionPoint
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (ℓ ^ v) x) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x.1 = x.1 := by
  cases v with
  | zero =>
      let G := universalDrinfeldGenericGroup R K
      have hxone : x = G.toAnthropicRelativeGroupLaw.one _ :=
        (G.toAnthropicRelativeGroupLaw.isTorsionPoint_one_iff _ x).mp (by simpa using! hx)
      rw [hxone]
      exact congrArg Subtype.val (G.toAnthropicRelativeGroupLaw.one_natural _ _
        (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)))
        (VasiuICM.CommGroupSchemeOver.algebraSpecMap_over σ.toAlgHom))
  | succ v =>
      exact universalDrinfeldGenericGroup_torsion_fixed R f
        (powerUnitDrinfeldLevel R ℓ hℓ hunit v) σ x hx

end VasiuICM.StandardModularUniversalProjectiveCurve
