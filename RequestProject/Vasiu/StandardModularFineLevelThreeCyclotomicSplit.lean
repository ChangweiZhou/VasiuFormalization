import RequestProject.Vasiu.StandardModularFineLevelThreeGaloisComponents
import RequestProject.Vasiu.CyclotomicThreeBaseChangeSplit

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# The fine level-three base splits into two components over `ℚ(ζ₃)`

The fine level-three coordinate ring carries the primitive cube root of unity
`zeta = B / (B + C)`, which by `levelPairing_basis` is the value of the
`μ₃`-pairing on the two universal level-three sections.  Its two complex values
are exchanged by complex conjugation (`complexComponent_conj`), so over `ℚ` the
fixed scheme is connected as far as that invariant can see, while over `ℚ(ζ₃)`
the invariant becomes constant on each of two pieces.

This file makes that splitting exact and unconditional at the ring level:

* `cycToCoordinateRing : ℚ(ζ₃) →ₐ[ℚ] CoordinateRing` sends the tautological root
  of unity to `zeta`, so the fine level-three base is a `ℚ(ζ₃)`-algebra;
* `cyclotomicSplitEquiv : CoordinateRing ⊗[ℚ] ℚ(ζ₃) ≃ₐ[CoordinateRing]
  CoordinateRing × CoordinateRing` is an isomorphism of `CoordinateRing`-algebras,
  under which `1 ⊗ ζ₃ ↦ (zeta, zeta²)`: the two factors are distinguished
  precisely by the two possible `μ₃`-pairing values of the universal basis;
* `cyclotomicSplitEquiv_galoisAction` shows that the nontrivial element of
  `Gal(ℚ(ζ₃)/ℚ)`, acting on the second tensor factor, exchanges the two
  components;
* `baseChange_exists_nontrivial_idempotent` records the geometric consequence:
  after base change to `ℚ(ζ₃)` the coordinate algebra acquires a nontrivial
  idempotent, so the base-changed scheme is disconnected.

This is the algebraic form of the Galois exchange of the two geometric
components proved on complex points in
`StandardModularFineLevelThreeGaloisComponents.lean`.  It is a statement about
the fixed affine base only; no claim about representability or about the
modular interpretation of the two components is made here.
-/

open TensorProduct

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open CyclotomicThreeSplit

noncomputable section

set_option synthInstance.maxHeartbeats 400000
-- Mathlib v4.34: these proofs need more room again.
set_option maxHeartbeats 800000

/-- The fine level-three base is a `ℚ(ζ₃)`-algebra: the tautological cube root of
unity of `ℚ(ζ₃)` is sent to the universal pairing value `zeta`. -/
def cycToCoordinateRing : Cyc →ₐ[ℚ] CoordinateRing :=
  AdjoinRoot.liftAlgHom phiThree (Algebra.ofId ℚ CoordinateRing) zeta (by
    simp [phiThree]
    linear_combination zeta_cyclotomic)

-- Mathlib v4.34: this proof needs the project-wide transparency setting.
set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem cycToCoordinateRing_zeta3 : cycToCoordinateRing zeta3 = zeta := by
  simp [cycToCoordinateRing, zeta3]

/-- `ℚ(ζ₃)` embeds into the fine level-three base: the universal pairing value is
a genuine primitive cube root of unity there, so the fixed scheme is not
geometrically connected over `ℚ`. -/
theorem cycToCoordinateRing_injective : Function.Injective cycToCoordinateRing :=
  (cycToCoordinateRing : Cyc →ₐ[ℚ] CoordinateRing).toRingHom.injective

/-- **Base change of the fine level-three base to `ℚ(ζ₃)` splits it into two
copies of itself.** -/
def cyclotomicSplitEquiv :
    (CoordinateRing ⊗[ℚ] Cyc) ≃ₐ[CoordinateRing] CoordinateRing × CoordinateRing :=
  splitEquiv zeta zeta_cyclotomic

/-- The two factors of the splitting are distinguished by the two possible values
of the `μ₃`-pairing of the universal level-three basis. -/
@[simp]
theorem cyclotomicSplitEquiv_tmul_zeta :
    cyclotomicSplitEquiv ((1 : CoordinateRing) ⊗ₜ[ℚ] zeta3) = (zeta, zeta ^ 2) :=
  splitEquiv_tmul_zeta zeta zeta_cyclotomic

/-- **The Galois involution of `ℚ(ζ₃)` exchanges the two components** of the
base-changed fine level-three base. -/
theorem cyclotomicSplitEquiv_galoisAction (x : CoordinateRing ⊗[ℚ] Cyc) :
    cyclotomicSplitEquiv (galoisAction x) = Prod.swap (cyclotomicSplitEquiv x) :=
  splitAlgHom_galoisAction zeta zeta_cyclotomic x

/-- After base change to `ℚ(ζ₃)` the fine level-three coordinate algebra has a
nontrivial idempotent: the base-changed scheme is disconnected. -/
theorem baseChange_exists_nontrivial_idempotent :
    ∃ e : CoordinateRing ⊗[ℚ] Cyc, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 :=
  exists_nontrivial_idempotent zeta zeta_cyclotomic

end

end StandardModularFineLevelThreeScheme
end VasiuICM
