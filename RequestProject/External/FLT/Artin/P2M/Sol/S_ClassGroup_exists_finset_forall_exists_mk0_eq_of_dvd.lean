import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_ClassGroup_exists_finset_forall_exists_mk0_eq_of_dvd.lean` (source SHA-256 `0ba3250103866714cfd6d653fc71a44c050ec08c4e23c10637b2285bd59f47e3`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_ClassGroup_exists_finset_forall_exists_mk0_eq_of_dvd

set_option autoImplicit false
open scoped nonZeroDivisors

theorem solution
    (R : Type*) [CommRing R] [IsDedekindDomain R] [Finite (ClassGroup R)] :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum R), ∀ c : ClassGroup R, ∃ I : (Ideal R)⁰,
      ClassGroup.mk0 I = c ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.asIdeal ∣ (I : Ideal R) → v ∈ S := by
  classical
  choose I hI using (ClassGroup.mk0_surjective (R := R))
  have hfin : (⋃ c : ClassGroup R, {v : IsDedekindDomain.HeightOneSpectrum R | v.asIdeal ∣ (I c : Ideal R)}).Finite :=
    Set.finite_iUnion fun c => Ideal.finite_factors (nonZeroDivisors.coe_ne_zero (I c))
  refine ⟨hfin.toFinset, fun c => ⟨I c, hI c, fun v hv => ?_⟩⟩
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_iUnion.2 ⟨c, hv⟩
