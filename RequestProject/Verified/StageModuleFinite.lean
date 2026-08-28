import RequestProject.Verified.AdjacentQuotientAlgAction
import Mathlib

/-!
# Module-finiteness of the stage rings (new-prompt §3)

Assuming the base stage `A₀ = B^{G}` is a Noetherian ring and `B` is module-finite
over `A₀`, every stage ring `A_i = B^{H_i}` is module-finite over `A₀`, and each
adjacent extension `A_i ⊆ A_{i+1}` is module-finite.

Main declarations:

* `TwoGroupTower.zero_le_stage` — `A₀ ⊆ A_i` for every `i` (since `H_i ≤ ⊤ = H_0`).
* `TwoGroupTower.stageOfZero` — the ring inclusion `A₀ →+* A_i`.
* `TwoGroupTower.stage_moduleFinite_over_zero` — `Module.Finite A₀ A_i`, proved by
  regarding `A_i` as an `A₀`-submodule of the Noetherian module `B`.
* `TwoGroupTower.adjacent_moduleFinite` — `Module.Finite A_i A_{i+1}`, since an
  `A₀`-generating family also generates over `A_i ⊇ A₀`.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **`A₀ ⊆ A_i`** (new-prompt §3).

The base stage `A₀ = B^{H_0} = B^{⊤}` is contained in every stage `A_i = B^{H_i}`,
because `H_i ≤ ⊤ = H_0`. -/
theorem zero_le_stage (T : TwoGroupTower B G) (i : ℕ) :
    StageRing T 0 ≤ StageRing T i := by
  have h : T.H i ≤ T.H 0 := by rw [T.H_zero]; exact le_top
  exact invariantSubring_mono_of_subgroup_le (B := B) h

/-- **The base inclusion `A₀ →+* A_i`** (new-prompt §3). -/
def stageOfZero (T : TwoGroupTower B G) (i : ℕ) : StageRing T 0 →+* StageRing T i :=
  Subring.inclusion (zero_le_stage T i)

/-- The `A₀`-algebra structure on `A_i` used for module-finiteness. -/
local instance instStageOfZeroAlgebra (T : TwoGroupTower B G) (i : ℕ) :
    Algebra (StageRing T 0) (StageRing T i) := (stageOfZero T i).toAlgebra

/-- Scalar tower `A₀ → A_i → B` (all maps are subring inclusions). -/
instance instScalarTowerStageB (T : TwoGroupTower B G) (i : ℕ) :
    IsScalarTower (StageRing T 0) (StageRing T i) B :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- **Module-finiteness of every stage over the base** (new-prompt §3).

If `A₀` is a Noetherian ring and `B` is module-finite over `A₀`, then `A_i` is
module-finite over `A₀`.  Proof: `A_i` embeds `A₀`-linearly into `B`, which is a
Noetherian `A₀`-module, so the submodule `A_i` is finitely generated. -/
theorem stage_moduleFinite_over_zero (T : TwoGroupTower B G)
    [IsNoetherianRing (StageRing T 0)] [Module.Finite (StageRing T 0) B] (i : ℕ) :
    Module.Finite (StageRing T 0) (StageRing T i) := by
  haveI : IsNoetherian (StageRing T 0) B :=
    isNoetherian_of_isNoetherianRing_of_finite (StageRing T 0) B
  refine Module.Finite.of_injective
    (IsScalarTower.toAlgHom (StageRing T 0) (StageRing T i) B).toLinearMap ?_
  exact Subtype.val_injective

/-- **Module-finiteness of each adjacent extension** (new-prompt §3).

If `A₀` is Noetherian and `B` is module-finite over `A₀`, then `A_{i+1}` is
module-finite over `A_i`: an `A₀`-generating family also generates over
`A_i ⊇ A₀`. -/
theorem adjacent_moduleFinite (T : TwoGroupTower B G)
    [IsNoetherianRing (StageRing T 0)] [Module.Finite (StageRing T 0) B]
    {i : ℕ} (hi : i < T.n) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    Module.Finite (StageRing T i) (StageRing T (i+1)) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  haveI : IsScalarTower (StageRing T 0) (StageRing T i) (StageRing T (i+1)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite (StageRing T 0) (StageRing T (i+1)) :=
    stage_moduleFinite_over_zero T (i+1)
  exact Module.Finite.of_restrictScalars_finite (StageRing T 0) (StageRing T i)
    (StageRing T (i+1))

end TwoGroupTower

end VasiuICM.Verified
