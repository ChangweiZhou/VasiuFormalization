import Mathlib.RingTheory.Flat.TorsionFree
import RequestProject.Concrete.AffineGroupBaseChange

/-!
# `K ⊗[R] A` for a *localization at a submonoid*, and extension–contraction of ideals

This module is the **π-localized** counterpart of
`RequestProject/Concrete/GenericFibreLocalization.lean`.

The two modules are deliberately kept apart, because they serve two different
constructions of Vasiu's §4.3:

* `VasiuICM.GenericFibreLocalization` is the **§4.3.7(3)** mechanism: `A` is an
  integral domain and `F = Frac(A)`.  It is stated for a fraction field and may
  only be used where the base really is a domain.
* `VasiuICM.PiLocalizedFibre` (this module) is the **§4.3.6(3)** mechanism: the
  base `R` is only *reduced*, has no fraction field, and the "generic fibre" of
  the source is the localization `R[1/π]` obtained by inverting the image of the
  uniformizer of the discrete valuation ring `O`.  Nothing here assumes
  `IsDomain R`, `Field K` or `IsFractionRing R K`.

Everything is proved for an arbitrary submonoid `S ⊆ R` and an arbitrary
localization `K` of `R` at `S`; `S = Submonoid.powers (algebraMap O R π)` and
`K = R[1/π]` is the case used by the source-facing §4.3.6 package.  The
fraction-field module is *not* an instance of this one at the level of Lean
declarations (it is not re-stated or re-proved here), so the API boundary
between the two remains visible in the dependency graph.

The mathematical content is the pair of closure facts

```text
extension (contraction J) = J          (generic-fibre recovery)
contraction (extension I) = I          (saturation / minimality)
```

for `O(G_{R[1/π]}) = R[1/π] ⊗[R] O(G_R)`, the actual base change constructed in
`RequestProject/Concrete/AffineGroupBaseChange.lean`.
-/

namespace VasiuICM.PiLocalizedFibre

open TensorProduct nonZeroDivisors

universe u u₂ v

section Incl

variable {R : Type u} [CommRing R]
variable (K : Type u₂) [CommRing K] [Algebra R K]
variable (A : Type v) [CommRing A] [Algebra R A]

/-- The canonical `R`-algebra map `A → K ⊗[R] A`, `a ↦ 1 ⊗ₜ a`.

At the level of coordinate algebras this is exactly
`VasiuICM.AffineGroupHopf.toBaseChange` for the base change along `R → K`; for
`K = R[1/π]` it is the comparison map of Vasiu §4.3.6(3) with the `π`-localized
("generic") fibre. -/
noncomputable abbrev incl : A →ₐ[R] K ⊗[R] A := Algebra.TensorProduct.includeRight

@[simp]
theorem incl_apply (a : A) : incl K A a = (1 : K) ⊗ₜ[R] a := rfl

end Incl

section Localization

variable {R : Type u} [CommRing R] (S : Submonoid R)
variable (K : Type u₂) [CommRing K] [Algebra R K] [IsLocalization S K]
variable (A : Type v) [CommRing A] [Algebra R A]

include S

/-- **`K ⊗[R] A` is the localization of the `R`-module `A` at `S`.**

The `π`-localized analogue of
`VasiuICM.GenericFibreLocalization.isLocalizedModule_mk`: the base-change
characterisation of localized modules, applied to an arbitrary localization
`K = S⁻¹R` instead of to a fraction field. -/
theorem isLocalizedModule_mk :
    IsLocalizedModule S (TensorProduct.mk R K A 1) := by
  rw [isLocalizedModule_iff_isBaseChange S K]
  exact TensorProduct.isBaseChange R A K

/-- **Common denominators.**  Every element of the `π`-localized fibre becomes
an element of the image of `A` after multiplication by an element of `S`. -/
theorem exists_smul_eq_one_tmul (t : K ⊗[R] A) :
    ∃ (s : S) (a : A), (s : R) • t = (1 : K) ⊗ₜ[R] a := by
  haveI := isLocalizedModule_mk S K A
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj S (TensorProduct.mk R K A 1) t
  exact ⟨s, a, hs⟩

/-- **The kernel of `A → K ⊗[R] A` is the `S`-torsion of `A`.**  For `K = R[1/π]`
this is the statement that `a` dies in the `π`-localized fibre exactly when
`π^n · a = 0` for some `n`. -/
theorem one_tmul_eq_zero_iff {a : A} :
    ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) = 0 ↔ ∃ s : S, (s : R) • a = 0 := by
  haveI := isLocalizedModule_mk S K A
  exact IsLocalizedModule.eq_zero_iff S (TensorProduct.mk R K A 1)

/-- **Generic-fibre recovery: `extension (contraction J) = J`.**

For *every* ideal `J` of `K ⊗[R] A` the extension of its contraction to `A` is
`J` again.  Unlike the fraction-field version
(`VasiuICM.GenericFibreLocalization.map_comap_eq`) the proof uses no inverse in
a field and no `Nontrivial R`: the elements of `S` are *units* in `K` by
`IsLocalization.map_units`, which is all that is needed. -/
theorem map_comap_eq (J : Ideal (K ⊗[R] A)) :
    Ideal.map (incl K A).toRingHom (Ideal.comap (incl K A).toRingHom J) = J := by
  refine le_antisymm Ideal.map_comap_le ?_
  intro t ht
  obtain ⟨s, a, hsa⟩ := exists_smul_eq_one_tmul S K A t
  have hsmul : (s : R) • t ∈ J := by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ ht
  rw [hsa] at hsmul
  have hone : ((1 : K) ⊗ₜ[R] a : K ⊗[R] A)
      ∈ Ideal.map (incl K A).toRingHom (Ideal.comap (incl K A).toRingHom J) :=
    Ideal.mem_map_of_mem _ hsmul
  obtain ⟨u, hu⟩ := IsLocalization.map_units (M := S) K s
  have ht' : t = ((u⁻¹ : Kˣ) : K) • ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) := by
    rw [← hsa, ← IsScalarTower.algebraMap_smul K (s : R) t, ← hu, smul_smul,
      Units.inv_mul, one_smul]
  rw [ht', Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hone

/-- **Common denominators inside an extended ideal.**

If `t` lies in the extension of an ideal `I` of `A`, then some `S`-multiple of
`t` is `1 ⊗ₜ a` for an actual element `a` of `I`. -/
theorem exists_smul_eq_one_tmul_mem (I : Ideal A) {t : K ⊗[R] A}
    (ht : t ∈ Ideal.map (incl (R := R) K A).toRingHom I) :
    ∃ (s : S) (a : A), a ∈ I ∧ (s : R) • t = (1 : K) ⊗ₜ[R] a := by
  rw [Ideal.map, ← Ideal.submodule_span_eq] at ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨1, b, hb, by simp⟩
  | zero => exact ⟨1, 0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨s₁, a₁, ha₁, h₁⟩ := hx
      obtain ⟨s₂, a₂, ha₂, h₂⟩ := hy
      refine ⟨s₁ * s₂, (s₂ : R) • a₁ + (s₁ : R) • a₂, ?_, ?_⟩
      · exact I.add_mem (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha₁)
          (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha₂)
      · have hrw : ((s₁ * s₂ : S) : R) • (x + y)
            = (s₂ : R) • ((s₁ : R) • x) + (s₁ : R) • ((s₂ : R) • y) := by
          push_cast
          rw [smul_add, smul_smul, smul_smul, mul_comm (s₂ : R) (s₁ : R)]
        rw [hrw, h₁, h₂, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
  | smul c x _ hx =>
      obtain ⟨s₁, a₁, ha₁, h₁⟩ := hx
      obtain ⟨s₂, d, h₂⟩ := exists_smul_eq_one_tmul S K A c
      refine ⟨s₂ * s₁, d * a₁, Ideal.mul_mem_left _ _ ha₁, ?_⟩
      have hrw : ((s₂ * s₁ : S) : R) • (c • x) = ((s₂ : R) • c) * ((s₁ : R) • x) := by
        push_cast
        rw [smul_mul_smul_comm, smul_eq_mul]
      rw [hrw, h₁, h₂, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- **Saturation: `contraction (extension I) = I` for an `S`-saturated ideal.**

If `I` is saturated with respect to multiplication by elements of `S` then `I`
is recovered from its `π`-localized fibre.  This is the ideal-theoretic content
of "a flat closed subscheme is determined by its generic fibre", in the
`π`-localized setting of §4.3.6(3). -/
theorem comap_map_eq_of_saturated (I : Ideal A)
    (hsat : ∀ (s : S) (a : A), (s : R) • a ∈ I → a ∈ I) :
    Ideal.comap (incl (R := R) K A).toRingHom (Ideal.map (incl (R := R) K A).toRingHom I) = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro a ha
  obtain ⟨s, b, hb, hsb⟩ := exists_smul_eq_one_tmul_mem S K A I ha
  have hsb' : ((1 : K) ⊗ₜ[R] ((s : R) • a) : K ⊗[R] A) = (1 : K) ⊗ₜ[R] b := by
    rw [← hsb]
    show _ = (s : R) • ((1 : K) ⊗ₜ[R] a)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  have hzero : ((1 : K) ⊗ₜ[R] ((s : R) • a - b) : K ⊗[R] A) = 0 := by
    rw [TensorProduct.tmul_sub, hsb', sub_self]
  obtain ⟨s', hs'⟩ := (one_tmul_eq_zero_iff S K A).1 hzero
  refine hsat (s' * s) a ?_
  have hsb'' : (s' : R) • ((s : R) • a) = (s' : R) • b :=
    sub_eq_zero.1 (by rw [← smul_sub]; exact hs')
  have hval : ((s' * s : S) : R) • a = (s' : R) • b := by
    push_cast
    rw [mul_smul]
    exact hsb''
  rw [hval, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hb

end Localization

/-! ## Flatness gives saturation

The saturation hypothesis of `comap_map_eq_of_saturated` is available whenever
the quotient is flat *and* the localizing submonoid consists of non-zero-divisors
— for `S = Submonoid.powers (algebraMap O R π)` this is the statement that the
uniformizer acts regularly on `R`, which in the source situation of §4.3.6(3)
follows from flatness of `R` over the discrete valuation ring `O` and is
recorded as `VasiuICM.PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat`.
-/

section Flat

variable {R : Type u} [CommRing R]
variable (A : Type v) [CommRing A] [Algebra R A]

/-- **A flat quotient is saturated with respect to non-zero-divisors.**

If `A ⧸ I` is `R`-flat then `I` is saturated with respect to any submonoid `S`
of non-zero-divisors of `R`. -/
theorem saturated_of_flat_quotient {S : Submonoid R} (hS : S ≤ nonZeroDivisors R)
    (I : Ideal A) [Module.Flat R (A ⧸ I)] (s : S) (a : A) (h : (s : R) • a ∈ I) :
    a ∈ I := by
  have hreg : IsSMulRegular (A ⧸ I) (s : R) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (hS s.2)
  have hmk : (s : R) • (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I ((s : R) • a) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    simp
  have h0 : (s : R) • (Ideal.Quotient.mk I a) = (s : R) • (0 : A ⧸ I) := by
    rw [smul_zero, hmk]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 h
  exact (Ideal.Quotient.eq_zero_iff_mem).1 (hreg h0)

end Flat

end VasiuICM.PiLocalizedFibre
