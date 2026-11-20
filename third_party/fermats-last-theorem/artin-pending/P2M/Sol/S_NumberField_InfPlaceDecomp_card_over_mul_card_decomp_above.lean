import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_ArchimedeanIdeleModule
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_InfPlaceDecomp_card_over_mul_card_decomp_above.lean` (source SHA-256 `7788ad7e4cf4bf5209678d67f8e2da755ff26659e7d2794d5405903e918dfd92`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_InfPlaceDecomp_card_over_mul_card_decomp_above

set_option autoImplicit false
open IsDedekindDomain NumberField

theorem solution (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra E K] [IsGalois E K] (v : InfinitePlace E) :
    Nat.card {w : InfinitePlace K // w.comap (algebraMap E K) = v} *
      Nat.card (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v)) = Nat.card (K ≃ₐ[E] K) := by
  have h0 := NumberField.ArchIdele.comap_above E K v
  have e : {w : InfinitePlace K // w.comap (algebraMap E K) = v} ≃
      MulAction.orbit (K ≃ₐ[E] K) (NumberField.ArchIdele.above E K v) :=
    Equiv.subtypeEquivRight fun w => by
      rw [NumberField.InfinitePlace.mem_orbit_iff, h0, eq_comm]
  rw [Nat.card_congr e]
  change Nat.card (MulAction.orbit (K ≃ₐ[E] K) (NumberField.ArchIdele.above E K v)) *
      Nat.card (MulAction.stabilizer (K ≃ₐ[E] K) (NumberField.ArchIdele.above E K v)) = _
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (K ≃ₐ[E] K) (NumberField.ArchIdele.above E K v))
