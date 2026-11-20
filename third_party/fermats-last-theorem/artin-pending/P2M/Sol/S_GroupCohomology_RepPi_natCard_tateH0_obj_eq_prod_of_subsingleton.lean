import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_RepPi
import RequestProject.External.FLT.Artin.Theorems.Thm_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_GroupCohomology_RepPi_natCard_tateH0_obj_eq_prod_of_subsingleton.lean` (source SHA-256 `392ae0d7e27ed2139d319209ef3b5d48bdb1c455193d4179885aa80698e5a37b`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_GroupCohomology_RepPi_natCard_tateH0_obj_eq_prod_of_subsingleton

set_option autoImplicit false
universe u
open CategoryTheory Rep

theorem solution {k G ι : Type u} [CommRing k] [Group G] [Fintype G]
    (F : ι → Rep.{u} k G) (s : Finset ι) (h : ∀ i, i ∉ s → Subsingleton (F i).tateH0) :
    Nat.card (GroupCohomology.RepPi.obj F).tateH0 = ∏ i ∈ s, Nat.card (F i).tateH0 := by
  classical
  obtain ⟨e⟩ := GroupCohomology.RepPi.nonempty_tateH0_obj_linearEquiv F
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun i => (F i).tateH0)),
    Nat.card_prod, Nat.card_pi, Finset.prod_coe_sort s (fun i => Nat.card (F i).tateH0)]
  haveI : ∀ i : {i // ¬ i ∈ s}, Subsingleton (F i).tateH0 := fun i => h i.1 i.2
  rw [Nat.card_of_subsingleton (0 : (i : {i // ¬ i ∈ s}) → (F i).tateH0), mul_one]
