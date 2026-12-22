/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from P2M/Sol/S_Algebra_isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 9bc18a37575df1f30cb6e4a2025dd1b4e45114a6.
Modified 2026-10-09: selected imports, ordinary namespaces and current
zero-dimensional localization APIs; all mathematical hypotheses retained.
See Anthropic/{LICENSE,NOTICE,NOS_DEFECT_STRATIFICATION_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicSmoothFieldFrobenius
import RequestProject.Reuse.AnthropicDenseFrobeniusLocalization
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.Tactic.Convert

set_option autoImplicit false

universe u

namespace NeronDenseGenericSmoothness

theorem isSmoothAt_of_forall_linearIndepOn_pow
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (p : ℕ) [ExpChar k p]
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B)
    (H : ∀ s : Finset (Localization.AtPrime 𝔮), LinearIndepOn k _root_.id (s : Set (Localization.AtPrime 𝔮)) →
      LinearIndepOn k (· ^ p) (s : Set (Localization.AtPrime 𝔮))) :
    Algebra.IsSmoothAt k 𝔮 := by
  classical

  haveI : Ring.KrullDimLE 0 (Localization.AtPrime 𝔮) :=
    Ring.KrullDimLE.of_isLocalization 𝔮 h𝔮 _
  have hfield : IsField (Localization.AtPrime 𝔮) :=
    Ring.KrullDimLE.isField_of_isReduced
  letI : Field (Localization.AtPrime 𝔮) := hfield.toField
  haveI : Algebra.EssFiniteType k (Localization.AtPrime 𝔮) := inferInstance
  show Algebra.FormallySmooth k (Localization.AtPrime 𝔮)
  rcases expChar_is_prime_or_one k p with hprime | hp1
  swap
  · subst hp1
    haveI : CharZero k := charZero_of_expChar_one' k
    haveI : PerfectField k := PerfectField.ofCharZero
    exact Algebra.FormallySmooth.of_perfectField
  · obtain ⟨s, hs, hsep⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hprime H
    have : Algebra.IsSeparable
        ↥(IntermediateField.adjoin k (Set.range ((↑) : s → Localization.AtPrime 𝔮))) (Localization.AtPrime 𝔮) := by
      convert hsep <;> try simp
      all_goals rfl
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

end NeronDenseGenericSmoothness

theorem Algebra.isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B) :
    Algebra.IsSmoothAt k 𝔮 := by
  classical
  obtain ⟨p, hp⟩ := ExpChar.exists k
  rcases hp with ⟨hp0⟩ | ⟨hpp, hpc⟩
  · haveI : ExpChar k 1 := ExpChar.zero
    exact NeronDenseGenericSmoothness.isSmoothAt_of_forall_linearIndepOn_pow 1 𝔮 h𝔮 (fun s hs => by simp only [pow_one] at hs ⊢; exact hs)
  · haveI : ExpChar k p := ExpChar.prime hpp
    refine NeronDenseGenericSmoothness.isSmoothAt_of_forall_linearIndepOn_pow p 𝔮 h𝔮 (fun s hs => ?_)
    refine Algebra.linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense p hpp S hdense
      (fun 𝔰 h𝔰 => ?_) 𝔮 h𝔮 s hs
    obtain ⟨K, iF, iA, hK, hne⟩ := hsep 𝔰 h𝔰
    exact ⟨K, iF, iA, fun t ht => @Algebra.FormallySmooth.linearIndepOn_pow_of_linearIndepOn_id k K _ iF iA hK p hpp _ t ht, hne⟩

