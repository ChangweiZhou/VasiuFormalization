/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, under Apache-2.0, file
`Definitions/Def_AlgebraicGeometry_RegularLocalRingRegularSequenceAscent.lean`.
See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}` and the vendored upstream copy in
`third_party/fermats-last-theorem/upstream/`.

Local changes: imports are rooted inside this repository; the upstream `Gates`/falsification
section (the p-adic and dual-number examples, unused by the smooth-stalk closure) is omitted.
-/
import RequestProject.External.FLT.SmoothRegular.QuotientNonZeroDivisorAscent

/-!
# Ascent of regularity along a regular sequence

Upstream FLT closure: if `rs` is a regular sequence in a Noetherian local ring `A` and the
quotient `A / (rs)` is regular local, then so is `A`.
-/


set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open IsLocalRing RingTheory Pointwise

namespace RegularLocalRingQuotientAscent

universe u

section Preliminaries

variable {A : Type*} [CommRing A]

theorem mem_nonZeroDivisors_of_isSMulRegular {x : A} (h : IsSMulRegular A x) :
    x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro a ha
    apply h
    simp only [smul_eq_mul, mul_zero]
    exact ha
  · intro a ha
    apply h
    simp only [smul_eq_mul, mul_zero]
    rw [mul_comm]
    exact ha

theorem ofList_ne_top_of_isRegular {rs : List A} (h : Sequence.IsRegular A rs) :
    Ideal.ofList rs ≠ ⊤ := by
  intro htop
  apply h.top_ne_smul
  rw [htop]
  simp

theorem mem_maximalIdeal_of_isRegular [IsLocalRing A] {rs : List A}
    (h : Sequence.IsRegular A rs) :
    ∀ r ∈ rs, r ∈ maximalIdeal A := fun _ hr =>
  IsLocalRing.le_maximalIdeal (ofList_ne_top_of_isRegular h) (Ideal.subset_span hr)

theorem spanFinrank_ofList_le_length (rs : List A) :
    (Ideal.ofList rs).spanFinrank ≤ rs.length := by
  classical

  have hset : {r : A | r ∈ rs} = (↑rs.toFinset : Set A) := by
    ext r
    simp
  have hfin : Set.Finite {r : A | r ∈ rs} := by
    rw [hset]
    exact rs.toFinset.finite_toSet
  have hcard : ({r : A | r ∈ rs}).ncard ≤ rs.length := by
    rw [hset, Set.ncard_coe_finset]
    exact rs.toFinset_card_le

  have hspan : (Submodule.span A {r : A | r ∈ rs}).spanFinrank ≤ ({r : A | r ∈ rs}).ncard :=
    Submodule.spanFinrank_span_le_ncard_of_finite hfin
  rw [Ideal.submodule_span_eq] at hspan
  exact hspan.trans hcard

end Preliminaries

section Ascent

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem spanFinrank_maximalIdeal_le_quotient_ofList_add_length (rs : List A)
    [IsLocalRing (A ⧸ Ideal.ofList rs)] :
    (maximalIdeal A).spanFinrank
      ≤ (maximalIdeal (A ⧸ Ideal.ofList rs)).spanFinrank + rs.length := by

  have hker_eq : RingHom.ker (Ideal.Quotient.mk (Ideal.ofList rs)) = Ideal.ofList rs :=
    Ideal.mk_ker
  have hkerfg : Submodule.FG (RingHom.ker (Ideal.Quotient.mk (Ideal.ofList rs))) := by
    rw [hker_eq]
    exact IsNoetherian.noetherian _
  have hker_le : (RingHom.ker (Ideal.Quotient.mk (Ideal.ofList rs))).spanFinrank
      ≤ rs.length := by
    rw [hker_eq]
    exact spanFinrank_ofList_le_length rs

  have h1 := spanFinrank_maximalIdeal_le_of_surjective (Ideal.Quotient.mk (Ideal.ofList rs))
    Ideal.Quotient.mk_surjective hkerfg
  omega

theorem isRegularLocalRing_of_isRegularLocalRing_quotient_ofList (rs : List A)
    (hreg : Sequence.IsRegular A rs)
    (hquot : IsRegularLocalRing (A ⧸ Ideal.ofList rs)) :
    IsRegularLocalRing A := by
  haveI := hquot

  have hkey : (maximalIdeal A).spanFinrank
      ≤ (maximalIdeal (A ⧸ Ideal.ofList rs)).spanFinrank + rs.length :=
    spanFinrank_maximalIdeal_le_quotient_ofList_add_length rs

  have hq : ((maximalIdeal (A ⧸ Ideal.ofList rs)).spanFinrank : WithBot ℕ∞)
      = ringKrullDim (A ⧸ Ideal.ofList rs) := hquot.spanFinrank_maximalIdeal

  have hdim : ringKrullDim (A ⧸ Ideal.ofList rs) + rs.length = ringKrullDim A :=
    ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg

  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A ?_
  rw [← hdim, ← hq]
  exact_mod_cast hkey

theorem isRegularLocalRing_of_isRegularLocalRing_quotient_isWeaklyRegular (rs : List A)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal A)
    (hreg : Sequence.IsWeaklyRegular A rs)
    (hquot : IsRegularLocalRing (A ⧸ Ideal.ofList rs)) :
    IsRegularLocalRing A :=
  isRegularLocalRing_of_isRegularLocalRing_quotient_ofList rs
    ((IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := A) hmem).mpr hreg)
    hquot

theorem isRegularLocalRing_of_isRegularLocalRing_quotient_regularSequence (rs : List A)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal A)
    (hreg : Sequence.IsRegular A rs)
    (hquot : IsRegularLocalRing (A ⧸ Ideal.ofList rs)) :
    IsRegularLocalRing A :=
  isRegularLocalRing_of_isRegularLocalRing_quotient_isWeaklyRegular rs hmem
    hreg.toIsWeaklyRegular hquot

theorem isRegularLocalRing_of_surjective_ker_ofList {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {B : Type u} [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (rs : List A)
    (hker : RingHom.ker f = Ideal.ofList rs)
    (hreg : Sequence.IsRegular A rs)
    (hB : IsRegularLocalRing B) :
    IsRegularLocalRing A := by
  haveI := hB

  have e : (A ⧸ Ideal.ofList rs) ≃+* B :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  exact isRegularLocalRing_of_isRegularLocalRing_quotient_ofList rs hreg
    (IsRegularLocalRing.of_ringEquiv e.symm)

end Ascent

section IteratedAscent

theorem isRegularLocalRing_of_isRegularLocalRing_quotient_ofList_iterated :
    ∀ (n : ℕ) (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (rs : List A),
      rs.length = n → Sequence.IsRegular A rs →
      IsRegularLocalRing (A ⧸ Ideal.ofList rs) → IsRegularLocalRing A := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ rs hlen hreg hquot
    cases rs with
    | nil =>

      rw [Ideal.ofList_nil] at hquot
      haveI := hquot
      exact IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot A)
    | cons x rest => exact absurd hlen (by simp)
  | succ n IH =>
    intro A _ _ _ rs hlen hreg hquot
    cases rs with
    | nil => exact absurd hlen (by simp)
    | cons x rest =>
      have hrestlen : rest.length = n := by simpa using! hlen

      obtain ⟨hxreg, hrestreg⟩ := (Sequence.isRegular_cons_iff' A x rest).mp hreg

      have hxm : x ∈ maximalIdeal A :=
        mem_maximalIdeal_of_isRegular hreg x (by simp)
      have hxnzd : x ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_isSMulRegular hxreg

      have hxne : Ideal.span {x} ≠ ⊤ := by
        rw [Ne, Ideal.span_singleton_eq_top]
        intro hu
        exact (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ hxm hu)
      haveI : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hxne
      haveI : IsLocalRing (A ⧸ Ideal.span {x}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
          Ideal.Quotient.mk_surjective

      have hsub : (Ideal.span {x} : Submodule A A) = x • (⊤ : Submodule A A) := by
        rw [← Submodule.ideal_span_singleton_smul]
        simp
      have e' : (A ⧸ Ideal.span {x}) ≃ₗ[A ⧸ Ideal.span {x}] QuotSMulTop x A :=
        LinearEquiv.extendScalarsOfSurjective
          (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
          (Submodule.quotEquivOfEq _ _ hsub)
      have hrestreg' : Sequence.IsRegular (A ⧸ Ideal.span {x})
          (rest.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
        (LinearEquiv.isRegular_congr e' _).mpr hrestreg

      have hquot' : IsRegularLocalRing ((A ⧸ Ideal.span {x}) ⧸
          Ideal.ofList (rest.map (Ideal.Quotient.mk (Ideal.span {x})))) := by
        haveI := hquot
        refine IsRegularLocalRing.of_ringEquiv (R := A ⧸ Ideal.ofList (x :: rest)) ?_
        exact (Ideal.quotEquivOfEq (Ideal.ofList_cons x rest)).trans
          (((DoubleQuot.quotQuotEquivQuotSup (Ideal.span {x}) (Ideal.ofList rest)).symm).trans
            (Ideal.quotEquivOfEq (Ideal.map_ofList _ _)))

      have hB : IsRegularLocalRing (A ⧸ Ideal.span {x}) :=
        IH (A ⧸ Ideal.span {x}) (rest.map (Ideal.Quotient.mk (Ideal.span {x})))
          (by rw [List.length_map]; exact hrestlen) hrestreg' hquot'

      exact isRegularLocalRing_of_isRegularLocalRing_quotient hxm hxnzd hB

theorem isRegularLocalRing_of_isRegularLocalRing_quotient_ofList_via_iterated_ascent
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (rs : List A)
    (hreg : Sequence.IsRegular A rs)
    (hquot : IsRegularLocalRing (A ⧸ Ideal.ofList rs)) :
    IsRegularLocalRing A :=
  isRegularLocalRing_of_isRegularLocalRing_quotient_ofList_iterated rs.length A rs rfl
    hreg hquot

end IteratedAscent

end RegularLocalRingQuotientAscent
