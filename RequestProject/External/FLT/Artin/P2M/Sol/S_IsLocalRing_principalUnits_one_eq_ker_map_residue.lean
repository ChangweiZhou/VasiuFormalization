import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LocalRing_PrincipalUnits
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_IsLocalRing_principalUnits_one_eq_ker_map_residue.lean` (source SHA-256 `04703b0f580f0d55c0e618705857287f6305bb5daa86c2d7ab2ab6c28a8c2972`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_IsLocalRing_principalUnits_one_eq_ker_map_residue

set_option autoImplicit false
open IsLocalRing

open IsLocalRing in
theorem solution {R : Type*} [CommRing R] [IsLocalRing R] :
    principalUnits R 1 = (Units.map (residue R : R →* ResidueField R)).ker := by
  ext u
  rw [mem_principalUnits_iff, pow_one, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one,
    MonoidHom.coe_coe, ← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
