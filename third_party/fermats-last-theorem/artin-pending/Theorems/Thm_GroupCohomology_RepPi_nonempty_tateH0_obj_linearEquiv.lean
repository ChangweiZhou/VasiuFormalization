import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_RepPi
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv.lean` (source SHA-256 `c195ae3c536d46a856226b126f3a440e686b9932842b5f90e0c5dd9598482fb4`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem GroupCohomology.RepPi.nonempty_tateH0_obj_linearEquiv {k G ι : Type u} [CommRing k] [Group G] [Fintype G]
    (F : ι → Rep.{u} k G) :
    Nonempty ((GroupCohomology.RepPi.obj F).tateH0 ≃ₗ[k] ((i : ι) → (F i).tateH0)) := by p2m_exact_reverting @_root_.P2MW.S_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv.solution
