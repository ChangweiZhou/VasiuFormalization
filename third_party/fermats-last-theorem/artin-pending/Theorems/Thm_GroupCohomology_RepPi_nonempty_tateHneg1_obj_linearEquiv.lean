import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_RepPi
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_GroupCohomology_RepPi_nonempty_tateHneg1_obj_linearEquiv

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_GroupCohomology_RepPi_nonempty_tateHneg1_obj_linearEquiv.lean` (source SHA-256 `081d358e82f70ee788c838e476255f21463b261a1326e6987666766df0cc7809`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem GroupCohomology.RepPi.nonempty_tateHneg1_obj_linearEquiv {k G ι : Type u} [CommRing k] [Group G] [Fintype G]
    (F : ι → Rep.{u} k G) :
    Nonempty ((GroupCohomology.RepPi.obj F).tateHneg1 ≃ₗ[k] ((i : ι) → (F i).tateHneg1)) := by p2m_exact_reverting @_root_.P2MW.S_GroupCohomology_RepPi_nonempty_tateHneg1_obj_linearEquiv.solution
