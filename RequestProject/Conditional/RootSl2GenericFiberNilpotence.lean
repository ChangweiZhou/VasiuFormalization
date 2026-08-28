import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Generic-fibre root-sl₂ nilpotence

This file isolates the representation-theoretic step in Proposition
`prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`.  Mathlib
provides the basic `sl₂` formulas but not the classification/decomposition
result needed here.  Accordingly, the classification theorem is exposed as the
small interface `IrreducibleRootSl2Nilpotence`; the global nilpotence conclusion
is proved from an explicit finite decomposition into invariant irreducible
summands and the stated dimension bounds.
-/

namespace VasiuICM

universe uK uL uV uW

/-- **External irreducible `sl₂` theorem used in Proposition
`prop:lie-recovery`, §3.2.**  This is the precise missing classification fact:
in characteristic zero, on an irreducible finite-dimensional `sl₂` module of
dimension at most `p`, the raising operator has `p`th power zero.  It concerns
one irreducible summand only and does not assert the global or integral
conclusion. -/
def IrreducibleRootSl2Nilpotence : Prop :=
  ∀ (K : Type uK) (L : Type uL) (W : Type uW)
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
    [FiniteDimensional K W],
    ∀ (h e f : L), IsSl2Triple h e f → LieModule.IsIrreducible K L W →
      ∀ p : ℕ, Module.finrank K W ≤ p → (LieModule.toEnd K L W e) ^ p = 0

/-- **Generic-fibre decomposition in Proposition `prop:lie-recovery`, §3.2.**
The module is explicitly identified with a finite product of invariant
finite-dimensional irreducible `sl₂` summands.  `intertwines` records the
actual Lie action, and `dimension_le` records the source's bound on every
irreducible dimension. No nilpotence conclusion is a field. -/
structure RootSl2DecompositionData
    (K : Type uK) (L : Type uL) (V : Type uV)
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] where
  p : ℕ
  h : L
  e : L
  f : L
  sl2 : IsSl2Triple h e f
  ι : Type
  finiteIndex : Fintype ι
  summand : ι → LieSubmodule K L V
  finiteDimensional : ∀ i, FiniteDimensional K (summand i)
  irreducible : ∀ i, LieModule.IsIrreducible K L (summand i)
  dimension_le : ∀ i, Module.finrank K (summand i) ≤ p
  decompose : ((i : ι) → summand i) ≃ₗ[K] V
  intertwines : ∀ (l : L) (w : (i : ι) → summand i),
    decompose (fun i => ⁅l, w i⁆) = ⁅l, decompose w⁆

namespace RootSl2DecompositionData

attribute [local instance] finiteIndex

/-- **Bounded irreducible root strings imply generic nilpotence in Proposition
`prop:lie-recovery`, §3.2.**  Applying the external irreducible `sl₂` theorem
summandwise and using the explicit intertwining decomposition proves the
*global generic-fibre* equality. -/
theorem raising_pow_eq_zero
    {K : Type uK} {L : Type uL} {V : Type uV}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (classification : IrreducibleRootSl2Nilpotence.{uK, uL, uV})
    (D : RootSl2DecompositionData K L V) :
    (LieModule.toEnd K L V D.e) ^ D.p = 0 := by
  letI (i : D.ι) : FiniteDimensional K (D.summand i) := D.finiteDimensional i
  have hsummand (i : D.ι) :
      (LieModule.toEnd K L (D.summand i) D.e) ^ D.p = 0 :=
    classification K L (D.summand i) D.h D.e D.f D.sl2 (D.irreducible i)
      D.p (D.dimension_le i)
  have hiterate (n : ℕ) (w : (i : D.ι) → D.summand i) :
      D.decompose
          (fun i => ((LieModule.toEnd K L (D.summand i) D.e) ^ n) (w i)) =
        ((LieModule.toEnd K L V D.e) ^ n) (D.decompose w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ']
      change D.decompose
          (fun i => ⁅D.e,
            ((LieModule.toEnd K L (D.summand i) D.e) ^ n) (w i)⁆) =
        ⁅D.e, ((LieModule.toEnd K L V D.e) ^ n) (D.decompose w)⁆
      rw [← ih]
      exact D.intertwines D.e _
  ext v
  let w := D.decompose.symm v
  change ((LieModule.toEnd K L V D.e) ^ D.p) v = 0
  rw [← D.decompose.apply_symm_apply v, ← hiterate D.p w]
  simp only [hsummand, LinearMap.zero_apply]
  exact D.decompose.map_zero

end RootSl2DecompositionData
end VasiuICM

#print axioms VasiuICM.RootSl2DecompositionData.raising_pow_eq_zero
