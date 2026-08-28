import RequestProject.Verified.FlatSMulIntersection

/-!
# Joint injectivity of the chart base changes of a flat module

For a finite family of ideals `I : ι → Ideal R` with `⨅ i, I i = ⊥` — an
exhaustive closed cover `Spec R = ⋃ i V(I i)` — and a **flat** module `M`, the
simultaneous base change

```
M → ∀ i, (R ⧸ I i) ⊗[R] M ,   m ↦ (1 ⊗ₜ m)ᵢ
```

is injective.  This is the `n`-chart generalisation of
`TwoIdealQuotientEqualizer.flatComponentPair_injective`, and it is the
uniqueness half of `n`-chart descent: a global section of a flat module is
determined by its restrictions to the charts.

The proof identifies `(R ⧸ I i) ⊗[R] M` with `M ⧸ (I i • ⊤)` and then uses
`Module.Flat.iInf_smul_top_eq_bot`: on a flat module the chart submodules
`I i • ⊤` still intersect in `⊥`.
-/

open TensorProduct

namespace VasiuICM

namespace FamilyFlatDescent

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Simultaneous base change of a module to a family of quotient charts. -/
noncomputable def chartFamilyMap (I : ι → Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] :
    M →ₗ[R] ∀ i, (R ⧸ I i) ⊗[R] M :=
  LinearMap.pi fun i => TensorProduct.mk R (R ⧸ I i) M 1

variable {M : Type*} [AddCommGroup M] [Module R M]

@[simp]
theorem chartFamilyMap_apply (I : ι → Ideal R) (m : M) (i : ι) :
    chartFamilyMap I M m i = (1 : R ⧸ I i) ⊗ₜ[R] m :=
  rfl

/-- An element of `M` whose class in `(R ⧸ I) ⊗[R] M` vanishes lies in
`I • ⊤`. -/
theorem mem_smul_top_of_one_tmul_eq_zero (I : Ideal R) (m : M)
    (h : (1 : R ⧸ I) ⊗ₜ[R] m = 0) : m ∈ I • (⊤ : Submodule R M) := by
  have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul M I) h
  rw [map_zero, show (1 : R ⧸ I) = Ideal.Quotient.mk I 1 from rfl,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h2
  exact (Submodule.Quotient.mk_eq_zero _).mp h2

/-- **Chart base changes of a flat module are jointly injective.**  For a
finite exhaustive closed cover `⨅ i, I i = ⊥` the simultaneous base change of a
flat module to the charts is injective. -/
theorem chartFamilyMap_injective [Fintype ι] [Module.Flat R M] (I : ι → Ideal R)
    (hbot : (⨅ i, I i) = ⊥) : Function.Injective (chartFamilyMap I M) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro m hm
  have h : ∀ i, m ∈ I i • (⊤ : Submodule R M) := fun i =>
    mem_smul_top_of_one_tmul_eq_zero (I i) m (congrFun (LinearMap.mem_ker.mp hm) i)
  have hmem : m ∈ ⨅ i, (I i • (⊤ : Submodule R M)) := Submodule.mem_iInf _ |>.2 h
  rw [Module.Flat.iInf_smul_top_eq_bot I hbot] at hmem
  exact hmem

/-- The elementwise form: two elements of a flat module which agree on every
chart of a finite exhaustive closed cover are equal. -/
theorem eq_of_forall_one_tmul_eq [Fintype ι] [Module.Flat R M] (I : ι → Ideal R)
    (hbot : (⨅ i, I i) = ⊥) {m n : M}
    (h : ∀ i, (1 : R ⧸ I i) ⊗ₜ[R] m = (1 : R ⧸ I i) ⊗ₜ[R] n) : m = n :=
  chartFamilyMap_injective I hbot (funext h)

end FamilyFlatDescent

end VasiuICM
