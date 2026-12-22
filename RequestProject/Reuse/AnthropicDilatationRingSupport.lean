/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from S_NeronModelInfra_exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob fd90f3f09de1fabc2eb08fe31dcaaf103a3a514c.
Modified 2026-10-09: split the genuine ring, geometric support and gluing producers;
use narrow imports and ordinary namespaces. Mathematical hypotheses are retained.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,NOS_CLOSED_DILATATION_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicAffineDilatationUniversalProperty
import Mathlib.AlgebraicGeometry.Morphisms.Affine

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
namespace NeronClosedDilatation
section RingLevel

variable {A : Type u} [CommRing A]

open AffineDilatation

theorem isSMulRegular_ring (I : Ideal A) (a : A) : IsSMulRegular (Ring I a) a := by
  intro x y h
  apply Subtype.ext
  have h' : ((a • x : Ring I a) : Localization.Away a) = ((a • y : Ring I a) : Localization.Away a) :=
    congrArg Subtype.val h
  simp only [Algebra.smul_def] at h'
  change algebraMap A (Localization.Away a) a * (x : Localization.Away a) =
    algebraMap A (Localization.Away a) a * (y : Localization.Away a) at h'
  exact (IsLocalization.Away.algebraMap_isUnit a).mul_left_cancel h'

theorem mul_left_cancel_algebraMap (I : Ideal A) (a : A) {x y : Ring I a}
    (h : algebraMap A (Ring I a) a * x = algebraMap A (Ring I a) a * y) : x = y := by
  refine isSMulRegular_ring I a (?_ : a • x = a • y)
  rwa [Algebra.smul_def, Algebra.smul_def]

theorem ringHom_ext {C : Type*} [CommRing C] (I : Ideal A) (a : A) (φ ψ : Ring I a →+* C)
    (hA : ∀ r : A, φ (algebraMap A (Ring I a) r) = ψ (algebraMap A (Ring I a) r))
    (hreg : ∀ c c' : C, φ (algebraMap A (Ring I a) a) * c = φ (algebraMap A (Ring I a) a) * c' → c = c') :
    φ = ψ := by
  apply RingHom.ext
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      change φ (divElem I a g hg) = ψ (divElem I a g hg)
      have h := congrArg φ (algebraMap_mul_divElem I a g hg)
      have h' := congrArg ψ (algebraMap_mul_divElem I a g hg)
      rw [map_mul] at h h'
      apply hreg
      rw [h, hA g, ← h', hA a]
  | algebraMap r => exact hA r
  | add x y hx hy ihx ihy =>
      have : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Ring I a) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
      have : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Ring I a) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul, map_mul, ihx, ihy]

theorem exists_ringHom {C : Type u} [CommRing C] (I : Ideal A) (a : A) (v : A →+* C)
    (hreg : ∀ c c' : C, v a * c = v a * c' → c = c')
    (hI : ∀ g ∈ I, ∃ c : C, v g = v a * c) :
    ∃ φ : Ring I a →+* C, φ.comp (algebraMap A (Ring I a)) = v := by
  letI : Algebra A C := v.toAlgebra
  have hreg' : IsSMulRegular C a := by
    intro c c' h
    exact hreg c c' (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using! h)
  have hI' : I.map (algebraMap A C) ≤ Ideal.span {algebraMap A C a} := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    obtain ⟨c, hc⟩ := hI g hg
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨c, by rw [mul_comm, RingHom.algebraMap_toAlgebra]; exact hc.symm⟩
  obtain ⟨⟨φ⟩, -⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a hreg' hI'
  exact ⟨φ.toRingHom, RingHom.ext fun r => φ.commutes r⟩

theorem algebraMap_bijective_of_isUnit (I : Ideal A) {a : A} (ha : IsUnit a) :
    Function.Bijective (algebraMap A (Ring I a)) := by
  have hle : Submonoid.powers a ≤ IsUnit.submonoid A := by
    rw [Submonoid.powers_le]; exact ha
  let e : A ≃ₐ[A] Localization.Away a := IsLocalization.atUnits A (Submonoid.powers a) hle
  have he : ∀ r : A, e r = algebraMap A (Localization.Away a) r := fun r => e.commutes r
  constructor
  · intro r s h
    have h' : (algebraMap A (Localization.Away a) r) = algebraMap A (Localization.Away a) s :=
      congrArg Subtype.val h
    rw [← he, ← he] at h'
    exact e.injective h'
  · rintro ⟨x, hx⟩
    refine ⟨e.symm x, Subtype.ext ?_⟩
    change algebraMap A (Localization.Away a) (e.symm x) = x
    rw [← he, AlgEquiv.apply_symm_apply]

theorem exists_ringEquiv_of_eq_unit_mul (I : Ideal A) (a b : A) (u : Aˣ) (hb : b = u * a)
    (ha : a ∈ I) :
    ∃ e : Ring I a ≃+* Ring I b,
      e.toRingHom.comp (algebraMap A (Ring I a)) = algebraMap A (Ring I b) := by
  have hb' : a = (u⁻¹ : Aˣ) * b := by rw [hb, ← mul_assoc, Units.inv_mul, one_mul]
  have hbI : b ∈ I := by rw [hb]; exact I.mul_mem_left _ ha

  have reg : ∀ (c d : A) (w : Aˣ), d = w * c → ∀ x y : Ring I c,
      algebraMap A (Ring I c) d * x = algebraMap A (Ring I c) d * y → x = y := by
    intro c d w hd x y h
    rw [hd, map_mul, mul_assoc, mul_assoc] at h
    have h2 := (((Units.map (algebraMap A (Ring I c)).toMonoidHom w).isUnit).mul_left_cancel h)
    exact mul_left_cancel_algebraMap I c h2
  have dvd : ∀ (c d : A) (w : Aˣ), d = w * c → ∀ g ∈ I, ∃ z : Ring I c,
      algebraMap A (Ring I c) g = algebraMap A (Ring I c) d * z := by
    intro c d w hd g hg
    refine ⟨algebraMap A (Ring I c) ((w⁻¹ : Aˣ) : A) * divElem I c g hg, ?_⟩
    rw [hd, map_mul, mul_assoc, ← mul_assoc (algebraMap A _ c), mul_comm (algebraMap A _ c),
      mul_assoc, algebraMap_mul_divElem, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  obtain ⟨φ, hφ⟩ := exists_ringHom I a (algebraMap A (Ring I b)) (reg b a u⁻¹ hb') (dvd b a u⁻¹ hb')
  obtain ⟨ψ, hψ⟩ := exists_ringHom I b (algebraMap A (Ring I a)) (reg a b u hb) (dvd a b u hb)
  have hφr : ∀ r, φ (algebraMap A _ r) = algebraMap A _ r := fun r => RingHom.congr_fun hφ r
  have hψr : ∀ r, ψ (algebraMap A _ r) = algebraMap A _ r := fun r => RingHom.congr_fun hψ r
  have h1 : ψ.comp φ = RingHom.id _ := by
    apply ringHom_ext I a
    · intro r; simp [hφr, hψr]
    · intro c c' h
      simp only [RingHom.comp_apply, hφr, hψr] at h
      exact mul_left_cancel_algebraMap I a h
  have h2 : φ.comp ψ = RingHom.id _ := by
    apply ringHom_ext I b
    · intro r; simp [hφr, hψr]
    · intro c c' h
      simp only [RingHom.comp_apply, hφr, hψr] at h
      exact mul_left_cancel_algebraMap I b h
  refine ⟨RingEquiv.ofRingHom φ ψ h2 h1, ?_⟩
  exact hφ

theorem nonempty_algEquiv_of_eq {I I' : Ideal A} {a a' : A} (hI : I = I') (ha : a = a') :
    Nonempty (Ring I a ≃ₐ[A] Ring I' a') := by
  subst hI ha
  exact ⟨AlgEquiv.refl⟩

theorem exists_ringEquiv_of_eq {I I' : Ideal A} {a a' : A} (hI : I = I') (ha : a = a') :
    ∃ e : Ring I a ≃+* Ring I' a', e.toRingHom.comp (algebraMap A (Ring I a)) = algebraMap A (Ring I' a') := by
  subst hI ha
  exact ⟨RingEquiv.refl _, rfl⟩

end RingLevel


end NeronClosedDilatation

