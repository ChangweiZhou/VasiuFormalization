import Mathlib.RingTheory.Flat.TorsionFree
import RequestProject.Concrete.AffineGroupBaseChange

/-!
# Integral-domain fraction-field localization and extension–contraction

This is implementation infrastructure for the standalone
`IntegralFractionFieldClosure` layer modelling Vasiu §4.3.7(3).  Here `R` is
an integral domain and `K = Frac(R)`.  It is not the generic-object layer of
corrected AE.3 §4.3.6(3), where the reduced descent base is localized only at
the image of the DVR uniformizer `π`.

This module supplies the narrowly scoped localization mathematics that
`RequestProject/Open/FlatSchematicClosureTarget.lean` needs in order to *derive*
— rather than assume — the two "closure" facts

```text
extension (contraction J) = J          (generic-fibre recovery)
contraction (extension I) = I          (saturation / minimality)
```

for the actual generic fibre `O(G_K) = K ⊗[R] O(G_R)` constructed in
`RequestProject/Concrete/AffineGroupBaseChange.lean`.

`AFFINE_GROUP_BASE_CHANGE_API_AUDIT.md` recorded that the pinned Mathlib has no
packaged algebra equivalence `K ⊗[R] A ≃ₐ[R] (R⁰)⁻¹A`.  What it *does* have is
the module-level statement, and that is all these two ideal-theoretic facts
need:

* `isLocalizedModule_iff_isBaseChange` together with `TensorProduct.isBaseChange`
  exhibits `a ↦ 1 ⊗ₜ a : A →ₗ[R] K ⊗[R] A` as a localization of the `R`-module
  `A` at the nonzero divisors `R⁰`;
* hence every element of `K ⊗[R] A` has a common denominator
  (`exists_smul_eq_one_tmul`) and the kernel of `a ↦ 1 ⊗ₜ a` is exactly the
  `R`-torsion (`one_tmul_eq_zero_iff`).

Everything else in this file is elementary ideal theory on top of those two.

No new axiom and no new hypothesis field: this module is the *replacement* for
the `closure_generic_fibre` and `closure_minimal` fields of the previous open
target.
-/

namespace VasiuICM.GenericFibreLocalization

open TensorProduct nonZeroDivisors

universe u u₂ v

section Incl

variable {R : Type u} [CommRing R]
variable (K : Type u₂) [CommRing K] [Algebra R K]
variable (A : Type v) [CommRing A] [Algebra R A]

/-- The canonical `R`-algebra map `A → K ⊗[R] A`, `a ↦ 1 ⊗ₜ a`.

At the level of coordinate algebras this is exactly
`VasiuICM.AffineGroupHopf.toGenericFibre`. -/
noncomputable abbrev incl : A →ₐ[R] K ⊗[R] A := Algebra.TensorProduct.includeRight

@[simp]
theorem incl_apply (a : A) : incl K A a = (1 : K) ⊗ₜ[R] a := rfl

end Incl

section Localization

variable {R : Type u} [CommRing R]
variable (K : Type u₂) [Field K] [Algebra R K] [IsFractionRing R K]
variable (A : Type v) [CommRing A] [Algebra R A]

/-! ## `K ⊗[R] A` is a localization of the `R`-module `A` -/

/-- **`K ⊗[R] A` is the localization of the `R`-module `A` at the nonzero
divisors of `R`.**

This is the one genuinely nontrivial Mathlib input of the module: the
base-change characterisation of localized modules applied to the fraction
field. -/
theorem isLocalizedModule_mk : IsLocalizedModule R⁰ (TensorProduct.mk R K A 1) := by
  rw [isLocalizedModule_iff_isBaseChange R⁰ K]
  exact TensorProduct.isBaseChange R A K

/-- **Common denominators.**  Every element of the generic fibre becomes an
element of the image of `A` after multiplication by a nonzero scalar. -/
theorem exists_smul_eq_one_tmul (t : K ⊗[R] A) :
    ∃ (r : R⁰) (a : A), (r : R) • t = (1 : K) ⊗ₜ[R] a := by
  haveI := isLocalizedModule_mk (R := R) K A
  obtain ⟨⟨a, r⟩, hr⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K A 1) t
  exact ⟨r, a, hr⟩

/-- **The kernel of `A → K ⊗[R] A` is the `R`-torsion of `A`.** -/
theorem one_tmul_eq_zero_iff {a : A} :
    ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) = 0 ↔ ∃ r : R⁰, (r : R) • a = 0 := by
  haveI := isLocalizedModule_mk (R := R) K A
  exact IsLocalizedModule.eq_zero_iff R⁰ (TensorProduct.mk R K A 1)

/-- **A flat algebra is schematically dense in its generic fibre.**

For a domain `R`, flatness of `A` makes the canonical coordinate map
`A → Frac(R) ⊗[R] A` injective.  This is the affine algebra statement used
when a flat integral group model is viewed as the schematic closure of its
generic fibre. -/
theorem incl_injective_of_flat [IsDomain R] [Module.Flat R A] :
    Function.Injective (incl (R := R) K A) :=
  Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)

/-- If the canonical map from an algebra to its fraction-field scalar
extension is injective, then the algebra is torsion-free over the base domain.
Indeed, any nonzero scalar annihilating `a` witnesses that `1 ⊗ a` vanishes;
injectivity then forces `a = 0`. -/
theorem isTorsionFree_of_incl_injective [IsDomain R]
    (hinj : Function.Injective (incl (R := R) K A)) :
    Module.IsTorsionFree R A := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r a hra
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr (hinj ?_)
    rw [map_zero]
    change ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) = 0
    rw [one_tmul_eq_zero_iff (R := R) K A]
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, hra⟩

/-- A nonzero divisor of `R` has nonzero image in the fraction field. -/
theorem algebraMap_ne_zero [Nontrivial R] (r : R⁰) : algebraMap R K (r : R) ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  exact (nonZeroDivisors.coe_ne_zero r) (hinj (by rw [h, map_zero]))

/-! ## Extension–contraction for ideals of the generic fibre -/

/-- **Generic-fibre recovery: `extension (contraction J) = J`.**

For *every* ideal `J` of `K ⊗[R] A` the extension of its contraction to `A` is
`J` again.  This is the standard extension–contraction identity for a
localization; here it is proved directly from the common-denominator lemma, so
it does not need a packaged `K ⊗[R] A ≃ (R⁰)⁻¹A`.

This theorem is what makes the field `closure_generic_fibre` of the old flat
schematic-closure target unnecessary. -/
theorem map_comap_eq [Nontrivial R] (J : Ideal (K ⊗[R] A)) :
    Ideal.map (incl K A).toRingHom (Ideal.comap (incl K A).toRingHom J) = J := by
  refine le_antisymm Ideal.map_comap_le ?_
  intro t ht
  obtain ⟨r, a, hra⟩ := exists_smul_eq_one_tmul K A t
  have hsmul : (r : R) • t ∈ J := by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ ht
  rw [hra] at hsmul
  have hone : ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) ∈ Ideal.map (incl K A).toRingHom (Ideal.comap (incl K A).toRingHom J) :=
    Ideal.mem_map_of_mem _ hsmul
  have hne := algebraMap_ne_zero (R := R) K r
  have ht' : t = (algebraMap R K (r : R))⁻¹ • ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) := by
    rw [← hra, ← IsScalarTower.algebraMap_smul K (r : R) t, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  rw [ht', Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hone

/-- **Common denominators inside an extended ideal.**

If `t` lies in the extension of an ideal `I` of `A`, then some nonzero multiple
of `t` is `1 ⊗ₜ a` for an actual element `a` of `I`. -/
theorem exists_smul_eq_one_tmul_mem (I : Ideal A) {t : K ⊗[R] A}
    (ht : t ∈ Ideal.map (incl K A).toRingHom I) :
    ∃ (r : R⁰) (a : A), a ∈ I ∧ (r : R) • t = (1 : K) ⊗ₜ[R] a := by
  rw [Ideal.map, ← Ideal.submodule_span_eq] at ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨1, b, hb, by simp⟩
  | zero => exact ⟨1, 0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨r₁, a₁, ha₁, h₁⟩ := hx
      obtain ⟨r₂, a₂, ha₂, h₂⟩ := hy
      refine ⟨r₁ * r₂, (r₂ : R) • a₁ + (r₁ : R) • a₂, ?_, ?_⟩
      · exact I.add_mem (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha₁)
          (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha₂)
      · have hrw : ((r₁ * r₂ : R⁰) : R) • (x + y)
            = (r₂ : R) • ((r₁ : R) • x) + (r₁ : R) • ((r₂ : R) • y) := by
          push_cast
          rw [smul_add, smul_smul, smul_smul, mul_comm (r₂ : R) (r₁ : R)]
        rw [hrw, h₁, h₂, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
  | smul c x _ hx =>
      obtain ⟨r₁, a₁, ha₁, h₁⟩ := hx
      obtain ⟨r₂, d, h₂⟩ := exists_smul_eq_one_tmul K A c
      refine ⟨r₂ * r₁, d * a₁, Ideal.mul_mem_left _ _ ha₁, ?_⟩
      have hrw : ((r₂ * r₁ : R⁰) : R) • (c • x) = ((r₂ : R) • c) * ((r₁ : R) • x) := by
        push_cast
        rw [smul_mul_smul_comm, smul_eq_mul]
      rw [hrw, h₁, h₂, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- **Saturation: `contraction (extension I) = I` for a saturated ideal.**

If `I` is saturated with respect to multiplication by nonzero divisors of `R`
— equivalently, if `A/I` is `R`-torsion-free — then `I` is recovered from its
generic fibre.

This is the ideal-theoretic content of "a flat closed subscheme is determined by
its generic fibre", and it is what makes the field `closure_minimal` of the old
flat schematic-closure target unnecessary. -/
theorem comap_map_eq_of_saturated (I : Ideal A)
    (hsat : ∀ (r : R⁰) (a : A), (r : R) • a ∈ I → a ∈ I) :
    Ideal.comap (incl (R := R) K A).toRingHom (Ideal.map (incl (R := R) K A).toRingHom I) = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro a ha
  obtain ⟨r, b, hb, hrb⟩ := exists_smul_eq_one_tmul_mem (R := R) K A I ha
  have hrb' : ((1 : K) ⊗ₜ[R] ((r : R) • a) : K ⊗[R] A) = (1 : K) ⊗ₜ[R] b := by
    rw [← hrb]
    show _ = (r : R) • ((1 : K) ⊗ₜ[R] a)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  have hzero : ((1 : K) ⊗ₜ[R] ((r : R) • a - b) : K ⊗[R] A) = 0 := by
    rw [TensorProduct.tmul_sub, hrb', sub_self]
  obtain ⟨s, hs⟩ := (one_tmul_eq_zero_iff (R := R) K A).1 hzero
  refine hsat (s * r) a ?_
  have hsb : (s : R) • ((r : R) • a) = (s : R) • b := sub_eq_zero.1 (by rw [← smul_sub]; exact hs)
  have hval : ((s * r : R⁰) : R) • a = (s : R) • b := by
    push_cast
    rw [mul_smul]
    exact hsb
  rw [hval, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hb

end Localization

/-! ## Flatness gives saturation -/

section Flat

variable {R : Type u} [CommRing R]
variable (A : Type v) [CommRing A] [Algebra R A]

/-- **A flat quotient is saturated.**

If `A ⧸ I` is `R`-flat then `I` is saturated with respect to nonzero divisors of
`R`.  (The converse fails over general noetherian bases — see
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md` — which is exactly why flatness is
still an input rather than a consequence.) -/
theorem saturated_of_flat_quotient (I : Ideal A) [Module.Flat R (A ⧸ I)]
    (r : R⁰) (a : A) (h : (r : R) • a ∈ I) : a ∈ I := by
  have hreg : IsSMulRegular (A ⧸ I) (r : R) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors r.2
  have hmk : (r : R) • (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I ((r : R) • a) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    simp
  have h0 : (r : R) • (Ideal.Quotient.mk I a) = (r : R) • (0 : A ⧸ I) := by
    rw [smul_zero, hmk]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 h
  exact (Ideal.Quotient.eq_zero_iff_mem).1 (hreg h0)

end Flat

end VasiuICM.GenericFibreLocalization

#print axioms VasiuICM.GenericFibreLocalization.saturated_of_flat_quotient
