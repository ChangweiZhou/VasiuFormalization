import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LocalRing_PrincipalUnits
import RequestProject.External.FLT.Artin.Theorems.Thm_IsLocalRing_principalUnits_one_eq_ker_map_residue
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_IsLocalRing_index_principalUnits_one.lean` (source SHA-256 `928c00370791d2a10b93b18fe87e30354757511a6d919514f7db669c058a1ba0`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_IsLocalRing_index_principalUnits_one

set_option autoImplicit false
open IsLocalRing

open IsLocalRing in
theorem solution {R : Type*} [CommRing R] [IsLocalRing R] :
    (principalUnits R 1).index = Nat.card (ResidueField R)ˣ := by
  have hsurj : Function.Surjective (Units.map (residue R : R →* ResidueField R)) :=
    surjective_units_map_of_local_ringHom _ residue_surjective inferInstance
  rw [IsLocalRing.principalUnits_one_eq_ker_map_residue, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
