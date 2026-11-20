import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_RepPi
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv.lean` (source SHA-256 `43afbf72af692687b604cff071ccaa5d3c25437ef503b95d99d0cce4088a6fd6`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv

set_option autoImplicit false
universe u
open CategoryTheory Rep

set_option maxHeartbeats 3200000

theorem solution {k G ι : Type u} [CommRing k] [Group G] [Fintype G]
    (F : ι → Rep.{u} k G) :
    Nonempty ((GroupCohomology.RepPi.obj F).tateH0 ≃ₗ[k] ((i : ι) → (F i).tateH0)) := by

  classical
  let P : Rep.{u} k G := GroupCohomology.RepPi.obj F
  have hnorm : ∀ (x : P) (i : ι), (P.ρ.norm x) i = (F i).ρ.norm (x i) := by
    intro x i
    simp only [Representation.norm, LinearMap.sum_apply]
    rw [Finset.sum_apply]
    rfl

  have hinv : ∀ (x : P), x ∈ P.ρ.invariants ↔ ∀ i, x i ∈ (F i).ρ.invariants := by
    intro x
    simp only [Representation.mem_invariants]
    constructor
    · intro h i g; exact congrFun (h g) i
    · intro h g; funext i; exact h i g
  let comp : ∀ i, P.ρ.invariants →ₗ[k] (F i).ρ.invariants := fun i =>
    { toFun := fun x => ⟨x.1 i, (hinv x.1).1 x.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : P.ρ.invariants →ₗ[k] ((i : ι) → (F i).tateH0) :=
    LinearMap.pi fun i => (LinearMap.range (F i).ρ.normBar).mkQ ∘ₗ comp i
  have hcompN : ∀ (x : P) (i : ι), comp i (P.ρ.normBar (Representation.Coinvariants.mk P.ρ x))
      = (F i).ρ.normBar (Representation.Coinvariants.mk (F i).ρ (x i)) := fun x i => Subtype.ext (by
    change (P.ρ.normBar (Representation.Coinvariants.mk P.ρ x) : P) i = ((F i).ρ.normBar _ : F i)
    rw [Representation.normBar_mk, Representation.normBar_mk, Representation.coe_normToInvariants_apply,
      Representation.coe_normToInvariants_apply, hnorm])
  have hL : LinearMap.range P.ρ.normBar ≤ LinearMap.ker L := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective P.ρ c
    rw [LinearMap.mem_ker]
    funext i
    change (LinearMap.range (F i).ρ.normBar).mkQ (comp i (P.ρ.normBar (Representation.Coinvariants.mk P.ρ x))) = 0
    rw [hcompN]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  let Φ : P.tateH0 →ₗ[k] ((i : ι) → (F i).tateH0) := (LinearMap.range P.ρ.normBar).liftQ L hL
  have hΦ : ∀ (z : P.ρ.invariants) (i : ι), Φ (Submodule.Quotient.mk z) i = Submodule.Quotient.mk (comp i z) :=
    fun z i => rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    induction t using Quotient.inductionOn' with
    | h z =>
      change Φ (Submodule.Quotient.mk z) = 0 at ht
      have hzi : ∀ i, ∃ y : F i, (F i).ρ.norm y = (z : P) i := fun i => by
        have h1 : Submodule.Quotient.mk (p := LinearMap.range (F i).ρ.normBar) (comp i z) = 0 := by
          rw [← hΦ, ht]; rfl
        obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
        obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective (F i).ρ c
        exact ⟨y, by
          have := congrArg Subtype.val hc
          rwa [Representation.normBar_mk, Representation.coe_normToInvariants_apply] at this⟩
      choose y hy using hzi
      change Submodule.Quotient.mk (p := LinearMap.range P.ρ.normBar) z = 0
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨Representation.Coinvariants.mk P.ρ (fun i => y i), Subtype.ext ?_⟩
      rw [Representation.normBar_mk, Representation.coe_normToInvariants_apply]
      funext i
      rw [hnorm, hy]
  have hsurj : Function.Surjective Φ := fun t => by
    have hti : ∀ i, ∃ z : (F i).ρ.invariants, Submodule.Quotient.mk z = t i := fun i =>
      Submodule.Quotient.mk_surjective _ (t i)
    choose z hz using hti
    refine ⟨Submodule.Quotient.mk ⟨fun i => (z i : F i), (hinv _).2 fun i => (z i).2⟩, ?_⟩
    funext i
    rw [hΦ, ← hz i]
    rfl
  exact ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩⟩
