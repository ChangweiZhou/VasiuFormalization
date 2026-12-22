import RequestProject.Vasiu.StandardModularUniversalDrinfeldBasisRepresentation
import RequestProject.Vasiu.StandardModularUniversalCoordinateMarking

/-! Actual finite higher-three-power basis algebras on the SAME universal
elliptic curve. This asserts no surjectivity, nonempty fibre, prescribed-lower-
marking alignment, or identification with an existing modular tower. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory NeronModelInfra StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem universalAbelianScheme_exists_threePower_basisAlgebra
    (r : ℕ) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra (CoordinateRing R) C)
      (_ : Module.Finite (CoordinateRing R) C)
      (Pu Qu : SchemeHomOver
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C)))
        (universalAbelianScheme R).hom)
      (_ : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C))) Pu Qu),
      ∀ (T : Type) [CommRing T] [Algebra (CoordinateRing R) T]
        (P Q : SchemeHomOver
          (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
          (universalAbelianScheme R).hom),
        (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
          (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q ↔
          ∃! ψ : C →ₐ[CoordinateRing R] T,
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Pu.1 = P.1 ∧
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Qu.1 = Q.1 := by
  have hn : 2 ≤ 3^(r+1) := by
    have hp : 0 < 3^r := Nat.pow_pos (by decide : 0 < 3)
    rw [pow_succ]
    omega
  have hu : IsUnit ((3^(r+1) : ℕ) : CoordinateRing R) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using!
      (coordinateThree_isUnit R).pow (r+1)
  exact universalAbelianScheme_exists_moduleFinite_represents_isDrinfeldBasisOver
    R (3^(r+1)) hn hu

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalAbelianScheme_exists_threePower_basisAlgebra
