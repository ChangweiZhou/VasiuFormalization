import RequestProject.Vasiu.StandardModularIntegralAdjointAlgebra
import RequestProject.Concrete.FiniteGroupInvariants

/-!
# The actual residual order-two deck action

The existing finite deck action is isolated from the broad production index.
Its declarations and names are unchanged. The additional theorem proves that
this actual action commutes with the actual coordinate localization map.
Va3 §3.4.5 motivates the residual finite quotient; the concrete deck formulas
are the repository model. This is an action of the residual order-two group,
not a claim that the full adelic group acts on one fixed finite level.
-/

noncomputable section
namespace VasiuICM
namespace StandardModularIntegralDeckQuotient
open StandardModularIntegralLevelThree (CoordinateRing)
open StandardModularIntegralDeckInvolution StandardModularIntegralAdjointQuotient
open VasiuICM.FiniteGroupQuotient

local instance affineSelfDistribMulAction (R : Type) [CommRing R] :
    DistribMulAction (StandardModularIntegralLevelThree.AffineRing R)
      (StandardModularIntegralLevelThree.AffineRing R) :=
  (Semiring.toModule (R := StandardModularIntegralLevelThree.AffineRing R)).toDistribMulAction

/-- **The order-two deck group.**  This is the finite group `H₀⁺ / K(3)` of
`StandardModularCorrectedCompactOpen.correctedQuotientEquiv`. -/
abbrev DeckGroup := Multiplicative (ZMod 2)

/-- The nontrivial element of the deck group. -/
def deckGen : DeckGroup := Multiplicative.ofAdd 1

theorem deckGroup_cases (g : DeckGroup) : g = 1 ∨ g = deckGen := by
  revert g
  decide

theorem deckGen_ne_one : deckGen ≠ 1 := by decide

section Action

variable (R : Type) [CommRing R]

/-- The integral deck involution as an actual ring automorphism. -/
def sigmaAut : RingAut (CoordinateRing R) := sigmaEquiv R

theorem sigmaAut_apply (x : CoordinateRing R) : sigmaAut R x = sigmaRingHom R x := rfl

theorem sigmaAut_sq : sigmaAut R * sigmaAut R = 1 := by
  apply RingEquiv.ext
  intro x
  show sigmaRingHom R (sigmaRingHom R x) = x
  exact sigmaRingHom_sigmaRingHom R x

/-- The actual homomorphism from the order-two group to the ring automorphisms
of the level-three coordinate ring sending the generator to the deck
involution. -/
def deckHom : DeckGroup →* RingAut (CoordinateRing R) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else sigmaAut R
  map_one' := by simp
  map_mul' g h := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hone : (1 + 1 : ZMod 2) = 0 := by decide
    have hg := hcases (Multiplicative.toAdd g)
    have hh := hcases (Multiplicative.toAdd h)
    have hmul : Multiplicative.toAdd (g * h) =
        Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
    rcases hg with hg | hg <;> rcases hh with hh | hh <;>
      simp [hmul, hg, hh, hone, sigmaAut_sq R]

/-- **The actual action of the order-two deck group** on the level-three
coordinate ring over `R`. -/
instance deckAction : MulSemiringAction DeckGroup (CoordinateRing R) :=
  MulSemiringAction.compHom _ (deckHom R)

@[simp] theorem deckGen_smul (x : CoordinateRing R) :
    deckGen • x = sigmaRingHom R x := rfl

/-- The deck action is by `R`-algebra automorphisms. -/
instance deckSMulComm : SMulCommClass DeckGroup R (CoordinateRing R) where
  smul_comm g r x := by
    have key : ∀ y : CoordinateRing R,
        sigmaRingHom R (r • y) = r • sigmaRingHom R y := by
      intro y
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      exact (sigmaAlg R).commutes r
    rcases deckGroup_cases g with hg | hg <;> subst hg
    · simp
    · simpa using! key x

/-- Membership in the invariants of the deck action is exactly deck
invariance. -/
theorem mem_invariantSubalgebra_iff_sigma (x : CoordinateRing R) :
    x ∈ invariantSubalgebra R (CoordinateRing R) DeckGroup ↔ sigmaRingHom R x = x := by
  rw [mem_invariantSubalgebra]
  constructor
  · intro h
    simpa using! h deckGen
  · intro h g
    rcases deckGroup_cases g with hg | hg <;> subst hg
    · simp
    · simpa using! h

/-- **The invariants of the deck action are the already constructed adjoint
ring** of `StandardModularIntegralAdjointQuotient`. -/
theorem invariantSubalgebra_eq_adjoint :
    invariantSubalgebra R (CoordinateRing R) DeckGroup = adjointSubalgebra R := by
  ext x
  rw [mem_invariantSubalgebra_iff_sigma, mem_adjointSubalgebra_iff]

end Action

variable (R : Type) [CommRing R] (K : Type) [CommRing K] [Algebra R K]

/-- The actual localization map intertwines the actual residual deck actions. -/
theorem coordMap_deck_smul (g : DeckGroup) (a : CoordinateRing R) :
    StandardModularIntegralLevelThree.coordMap R K (g • a) =
      g • StandardModularIntegralLevelThree.coordMap R K a := by
  rcases deckGroup_cases g with rfl | rfl
  · simp
  · change StandardModularIntegralLevelThree.coordMap R K (sigmaRingHom R a) =
      sigmaRingHom K (StandardModularIntegralLevelThree.coordMap R K a)
    exact coordMap_sigmaRingHom R K a

end StandardModularIntegralDeckQuotient
end VasiuICM
#print axioms VasiuICM.StandardModularIntegralDeckQuotient.invariantSubalgebra_eq_adjoint
#print axioms VasiuICM.StandardModularIntegralDeckQuotient.coordMap_deck_smul
