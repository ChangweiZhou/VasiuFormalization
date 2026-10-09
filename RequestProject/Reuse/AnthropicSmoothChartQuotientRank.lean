/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted 2026-10-09 from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_Algebra_exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span.lean
Upstream blob: ea5d63c725d50b880d4ad8dedc0bf5f2b2a9bd0e; donor lines 527–600.
The source is split at natural declarations with selected imports and ordinary
helper namespaces. Alias-only donor wrappers are omitted; full hypotheses and
mathematical arguments are retained. Current localization/order APIs are used.
See Anthropic/{LICENSE,NOTICE,NOS_SMOOTH_CHART_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicSmoothChartQuotientSmooth
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace AnthropicSmoothChartData

set_option maxHeartbeats 3200000 in
theorem quot_rank
    {R : Type u} [CommRing R]
    (π : R) (k : Type u) [Field k] [Algebra R k] (hk : Function.Surjective (algebraMap R k))
    {C : Type u} [CommRing C] [Algebra R C]
    {r n : ℕ} (W : Fin r ⊕ Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hb : ∀ i, b i = D R C (W i))
    (JC : Ideal C) (hJC : JC = Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr))))
    [Algebra k (C ⧸ JC)] [IsScalarTower R k (C ⧸ JC)]
    (v : Ideal (C ⧸ JC)) [v.IsPrime] :
    Module.finrank v.ResidueField (v.ResidueField ⊗[C ⧸ JC] Ω[(C ⧸ JC)⁄k]) ≤ r := by
  classical

  let u : Fin r → Ω[(C ⧸ JC)⁄k] := fun i => D k (C ⧸ JC) (algebraMap C (C ⧸ JC) (W (Sum.inl i)))
  have hz0 : ∀ j : Fin n, algebraMap C (C ⧸ JC) (W (Sum.inr j)) = 0 := by
    intro j
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, hJC]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hspanB : Submodule.span (C ⧸ JC) (Set.range u) = ⊤ := by
    rw [_root_.eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : D k (C ⧸ JC) (Ideal.Quotient.mk JC c) = KaehlerDifferential.map R k C (C ⧸ JC) (D R C c) := by
      rw [KaehlerDifferential.map_D]; rfl
    rw [SetLike.mem_coe, h1, ← b.sum_repr (D R C c), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.map_smul_of_tower, hb, KaehlerDifferential.map_D]
    refine Submodule.smul_of_tower_mem _ _ ?_
    rcases i with i | j
    · exact Submodule.subset_span ⟨i, rfl⟩
    · rw [hz0 j, map_zero]; exact Submodule.zero_mem _

  let u' : Fin r → v.ResidueField ⊗[(C ⧸ JC)] Ω[(C ⧸ JC)⁄k] := fun i => (1 : v.ResidueField) ⊗ₜ[(C ⧸ JC)] u i
  have hspanv.ResidueField : Submodule.span v.ResidueField (Set.range u') = ⊤ := by
    rw [_root_.eq_top_iff]
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul c ω =>
      have hω : ω ∈ Submodule.span (C ⧸ JC) (Set.range u) := by rw [hspanB]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        have : c ⊗ₜ[(C ⧸ JC)] u i = c • u' i := by
          change c ⊗ₜ[(C ⧸ JC)] u i = c • ((1 : v.ResidueField) ⊗ₜ[(C ⧸ JC)] u i)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        rw [← TensorProduct.smul_tmul]
        have : (a • c) ⊗ₜ[(C ⧸ JC)] x = (algebraMap (C ⧸ JC) v.ResidueField a) • (c ⊗ₜ[(C ⧸ JC)] x) := by
          rw [TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
        rw [this]
        exact Submodule.smul_mem _ _ hx
  rw [← finrank_top, ← hspanv.ResidueField]
  exact (finrank_range_le_card u').trans (by simp)

theorem quot_smooth_and_rank
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C : Type u} [CommRing C] [Algebra R C] (hC : Algebra.IsStandardSmooth R C)
    {r n : ℕ} (W : Fin r ⊕ Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hb : ∀ i, b i = D R C (W i))
    (JC : Ideal C) (hJC : JC = Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr))))
    [Algebra (IsLocalRing.ResidueField R) (C ⧸ JC)] [IsScalarTower R (IsLocalRing.ResidueField R) (C ⧸ JC)] :
    Algebra.FiniteType (IsLocalRing.ResidueField R) (C ⧸ JC) ∧
    Algebra.Smooth (IsLocalRing.ResidueField R) (C ⧸ JC) ∧
    ∀ (v : Ideal (C ⧸ JC)) [v.IsPrime],
      Module.finrank v.ResidueField (v.ResidueField ⊗[C ⧸ JC] Ω[(C ⧸ JC)⁄IsLocalRing.ResidueField R]) ≤ r := by
  obtain ⟨h1, h2⟩ := AnthropicSmoothChartQuotientSmooth.quot_smooth π hπ hC W b hb JC hJC
  exact ⟨h1, h2, fun v _ => quot_rank π (IsLocalRing.ResidueField R) Ideal.Quotient.mk_surjective W b hb JC hJC v⟩

end AnthropicSmoothChartData

