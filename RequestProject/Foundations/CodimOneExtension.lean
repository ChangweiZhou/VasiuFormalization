import Mathlib.RingTheory.DiscreteValuationRing.Basic
import RequestProject.Verified.SmoothOverFieldReduced

/-!
# Extension across the special fibre, checked at its generic points

Iteration 2, track C (feasibility of a small modular extension-property proof; see
`docs/ITERATION_01_REVIEW_2026-09-24.md` and the external review of 2026-09-24).

Let `A` be an algebra over a DVR with uniformizer `π`, flat (so `π` is a nonzerodivisor on
`A`), with **reduced special fibre** `A/πA`.  Then an element of `A[1/π]` lies in `A` as soon as
it lies in `A_𝔭` for every prime `𝔭` minimal over `πA` — the generic points of the special
fibre.  Consequently a ring map `B → A[1/π]` factors uniquely through `A` once it does so at
those generic points (`existsUnique_lift_of_forall_minimalPrimes`).

This is the affine step of the codimension-one extension argument: a generic morphism
`Spec A_K → Spec B` from a test scheme into an affine model extends to `Spec A → Spec B` iff it
extends over the local rings at the generic points of the special fibre.  For an affine tower
`𝓜 = lim Spec B_i` the same applies to `B = colim B_i`.

**Scope.**  The general form for normal Noetherian test schemes needs
`A = ⋂_{ht 𝔭 = 1} A_𝔭`, which pinned Mathlib does not have.  Reducedness of `A/πA` replaces it:
`πA` is then radical, hence the intersection of the primes minimal over it
(`Ideal.sInf_minimalPrimes`).  It holds for every smooth algebra over a DVR
(`isReduced_quotient_map_of_smooth`), i.e. for the smooth test class, but not for all regular
test schemes (a ramified DVR over `ℤ_(p)` has nonreduced special fibre).

Not done here: gluing over non-affine test schemes (uniqueness by separatedness), the bridge
from the repository's `genericFibre` (a pullback) to `A[1/π]`, and the arithmetic input at the
generic points of the special fibre (Néron–Ogg–Šafarevič over an arbitrary DVR of mixed
characteristic, plus extension of the level marking).
-/

namespace VasiuICM
namespace CodimOneExtension

open Ideal TensorProduct

universe u

section Ring

variable {A : Type*} [CommRing A]

/-- Membership in a radical principal ideal is checked at its minimal primes. -/
theorem mem_span_of_forall_minimalPrimes {π a : A}
    (hred : IsReduced (A ⧸ Ideal.span {π}))
    (h : ∀ p ∈ (Ideal.span {π}).minimalPrimes, ∃ s ∉ p, s * a ∈ Ideal.span {π}) :
    a ∈ Ideal.span {π} := by
  have hrad : (Ideal.span {π}).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hred
  rw [← hrad.radical, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
  intro p hp
  obtain ⟨s, hs, hsa⟩ := h p hp
  have hpp : Ideal.IsPrime p := hp.1.1
  have : s * a ∈ p := hp.1.2 hsa
  exact (hpp.mem_or_mem this).resolve_left hs

/-- The same for powers of a nonzerodivisor with radical principal ideal. -/
theorem mem_span_pow_of_forall_minimalPrimes {π : A} (hπ : π ∈ nonZeroDivisors A)
    (hred : IsReduced (A ⧸ Ideal.span {π})) (n : ℕ) {a : A}
    (h : ∀ p ∈ (Ideal.span {π}).minimalPrimes, ∃ s ∉ p, s * a ∈ Ideal.span {π ^ n}) :
    a ∈ Ideal.span {π ^ n} := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h1 : a ∈ Ideal.span {π} := by
      refine mem_span_of_forall_minimalPrimes hred fun p hp => ?_
      obtain ⟨s, hs, hsa⟩ := h p hp
      refine ⟨s, hs, ?_⟩
      rw [Ideal.mem_span_singleton] at hsa ⊢
      exact (dvd_pow_self π n.succ_ne_zero).trans hsa
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp h1
    have : a' ∈ Ideal.span {π ^ n} := by
      refine ih fun p hp => ?_
      obtain ⟨s, hs, hsa⟩ := h p hp
      refine ⟨s, hs, ?_⟩
      rw [Ideal.mem_span_singleton] at hsa ⊢
      obtain ⟨c, hc⟩ := hsa
      refine ⟨c, ?_⟩
      have h0 : (s * a' - π ^ n * c) * π = 0 := by rw [pow_succ] at hc; linear_combination hc
      have := (mem_nonZeroDivisors_iff_right.mp hπ) _ h0
      exact sub_eq_zero.mp this
    rw [Ideal.mem_span_singleton] at this ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left π this

/-- An element of `A[1/π]` that is integral at every minimal prime over `πA` lies in `A`. -/
theorem mem_range_of_forall_minimalPrimes {π : A} (hπ : π ∈ nonZeroDivisors A)
    (hred : IsReduced (A ⧸ Ideal.span {π})) (x : Localization.Away π)
    (h : ∀ p ∈ (Ideal.span {π}).minimalPrimes, ∃ s ∉ p, ∃ c : A,
      algebraMap A (Localization.Away π) s * x = algebraMap A _ c) :
    x ∈ (algebraMap A (Localization.Away π)).range := by
  have hinj : Function.Injective (algebraMap A (Localization.Away π)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hπ)
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj π x
  rw [← map_pow] at hx
  have hmem : a ∈ Ideal.span {π ^ n} := by
    refine mem_span_pow_of_forall_minimalPrimes hπ hred n fun p hp => ?_
    obtain ⟨s, hs, c, hc⟩ := h p hp
    refine ⟨s, hs, Ideal.mem_span_singleton.mpr ⟨c, hinj ?_⟩⟩
    rw [map_mul, map_mul, ← hx, ← mul_assoc, hc, mul_comm]
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨d, ?_⟩
  have hu : IsUnit (algebraMap A (Localization.Away π) (π ^ n)) :=
    IsLocalization.map_units (M := Submonoid.powers π) _ ⟨π ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers π) n⟩
  apply hu.mul_right_cancel
  rw [hx, map_mul, mul_comm]

/-- A ring map into `A[1/π]`, integral at every minimal prime over `πA`, factors uniquely
through `A`. -/
theorem existsUnique_lift_of_forall_minimalPrimes {B : Type*} [CommRing B] {π : A}
    (hπ : π ∈ nonZeroDivisors A) (hred : IsReduced (A ⧸ Ideal.span {π}))
    (φ : B →+* Localization.Away π)
    (h : ∀ b : B, ∀ p ∈ (Ideal.span {π}).minimalPrimes, ∃ s ∉ p, ∃ c : A,
      algebraMap A (Localization.Away π) s * φ b = algebraMap A _ c) :
    ∃! ψ : B →+* A, (algebraMap A (Localization.Away π)).comp ψ = φ := by
  have hinj : Function.Injective (algebraMap A (Localization.Away π)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hπ)
  let e := RingEquiv.ofBijective (algebraMap A (Localization.Away π)).rangeRestrict
    ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), RingHom.rangeRestrict_surjective _⟩
  have hrange : ∀ b, φ b ∈ (algebraMap A (Localization.Away π)).range := fun b =>
    mem_range_of_forall_minimalPrimes hπ hred (φ b) (h b)
  refine ⟨e.symm.toRingHom.comp (φ.codRestrict _ hrange), ?_, ?_⟩
  · ext b
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨φ b, hrange b⟩)
  · intro ψ hψ
    ext b
    apply hinj
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← RingHom.comp_apply, hψ]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨φ b, hrange b⟩)).symm

end Ring

/-- **A smooth algebra over a local ring has reduced special fibre.**  The special fibre is
`A ⊗_O k`, smooth over the residue field `k`, hence reduced. -/
theorem isReduced_quotient_map_of_smooth {O A : Type u} [CommRing O] [IsLocalRing O]
    [CommRing A] [Algebra O A] [Algebra.Smooth O A] :
    IsReduced (A ⧸ (IsLocalRing.maximalIdeal O).map (algebraMap O A)) := by
  letI : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (IsLocalRing.maximalIdeal O)
  haveI : Algebra.Smooth (O ⧸ IsLocalRing.maximalIdeal O) ((O ⧸ IsLocalRing.maximalIdeal O) ⊗[O] A) := inferInstance
  haveI : IsReduced ((O ⧸ IsLocalRing.maximalIdeal O) ⊗[O] A) := VasiuICM.SmoothReduced.isReduced_of_smooth (O ⧸ IsLocalRing.maximalIdeal O) _
  haveI : IsReduced (A ⊗[O] (O ⧸ IsLocalRing.maximalIdeal O)) :=
    isReduced_of_injective (Algebra.TensorProduct.comm O A (O ⧸ IsLocalRing.maximalIdeal O)).toRingHom
      (Algebra.TensorProduct.comm O A (O ⧸ IsLocalRing.maximalIdeal O)).injective
  exact isReduced_of_injective e.toRingHom e.injective

/-- **The codimension-one extension criterion for a smooth algebra over a DVR.**  Let `π` be a
uniformizer of the DVR `O` and `A` a smooth `O`-algebra on which `π` is a nonzerodivisor.  A ring
map `B → A[1/π]` factors uniquely through `A` as soon as, for every generic point `𝔭` of the
special fibre of `Spec A`, every value lies in `A_𝔭`. -/
theorem existsUnique_lift_of_smooth {O A B : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] [Algebra.Smooth O A]
    [CommRing B] {π : O} (hπ : Irreducible π)
    (hπA : algebraMap O A π ∈ nonZeroDivisors A)
    (φ : B →+* Localization.Away (algebraMap O A π))
    (h : ∀ b : B, ∀ p ∈ (Ideal.span {algebraMap O A π}).minimalPrimes, ∃ s ∉ p, ∃ c : A,
      algebraMap A (Localization.Away (algebraMap O A π)) s * φ b = algebraMap A _ c) :
    ∃! ψ : B →+* A, (algebraMap A (Localization.Away (algebraMap O A π))).comp ψ = φ := by
  have hred : IsReduced (A ⧸ Ideal.span {algebraMap O A π}) := by
    have := isReduced_quotient_map_of_smooth (O := O) (A := A)
    rwa [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at this
  exact existsUnique_lift_of_forall_minimalPrimes hπA hred φ h

end CodimOneExtension
end VasiuICM

#print axioms VasiuICM.CodimOneExtension.existsUnique_lift_of_forall_minimalPrimes
#print axioms VasiuICM.CodimOneExtension.existsUnique_lift_of_smooth
