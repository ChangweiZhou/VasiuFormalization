/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted 2026-10-09 from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_Algebra_exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span.lean
Upstream blob: ea5d63c725d50b880d4ad8dedc0bf5f2b2a9bd0e; donor lines 14–211.
The source is split at natural declarations with selected imports and ordinary
helper namespaces. Alias-only donor wrappers are omitted; full hypotheses and
mathematical arguments are retained. Current localization/order APIs are used.
See Anthropic/{LICENSE,NOTICE,NOS_SMOOTH_CHART_SOURCES.json}.
-/
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Extension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace AnthropicSmoothChartResidue

theorem span_one_tmul_D_eq_top {R A κ : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing κ] [Algebra A κ] :
    Submodule.span κ (Set.range fun a : A => (1 : κ) ⊗ₜ[A] D R A a) = ⊤ := by
  rw [_root_.eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul c ω =>
    have hω : ω ∈ Submodule.span A (Set.range (D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have : c ⊗ₜ[A] D R A a = c • ((1 : κ) ⊗ₜ[A] D R A a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [← TensorProduct.smul_tmul]
      have : (a • c) ⊗ₜ[A] x = (algebraMap A κ a) • (c ⊗ₜ[A] x) := by
        rw [TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
      rw [this]
      exact Submodule.smul_mem _ _ hx

theorem exists_b0 {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (J : Ideal A) (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (r n : ℕ) (yb : Fin r → A) (zb : Fin n → A), (∀ j, zb j ∈ J) ∧
      (∃ b₀ : Module.Basis (Fin r ⊕ Fin n) 𝔭.ResidueField (𝔭.ResidueField ⊗[A] Ω[A⁄R]),
        ∀ i, b₀ i = (1 : 𝔭.ResidueField) ⊗ₜ[A] D R A (Sum.elim yb zb i)) ∧
      (∀ z ∈ J, (1 : 𝔭.ResidueField) ⊗ₜ[A] D R A z ∈
        Submodule.span 𝔭.ResidueField (Set.range fun j : Fin n => (1 : 𝔭.ResidueField) ⊗ₜ[A] D R A (zb j))) := by
  classical
  set κ := 𝔭.ResidueField with hκ
  let v : A → κ ⊗[A] Ω[A⁄R] := fun a => (1 : κ) ⊗ₜ[A] D R A a

  obtain ⟨bJ, hbJJ, -, hJspan, hbJli⟩ :=
    exists_linearIndepOn_extension (K := κ) (v := v) (linearIndepOn_empty κ v) (Set.empty_subset (J : Set A))

  obtain ⟨b, -, hbJb, hspan, hbli⟩ := exists_linearIndepOn_extension (K := κ) (v := v) hbJli (Set.subset_univ bJ)

  have htop : ⊤ ≤ Submodule.span κ (Set.range fun i : b => v i) := by
    have hr : Set.range (fun i : b => v i) = v '' b := by
      ext x; simp
    rw [hr, ← span_one_tmul_D_eq_top (R := R) (A := A) (κ := κ), Submodule.span_le, ← Set.image_univ]
    exact hspan
  let B₀ : Module.Basis b κ (κ ⊗[A] Ω[A⁄R]) := Module.Basis.mk hbli htop
  haveI : Module.Finite κ (κ ⊗[A] Ω[A⁄R]) := inferInstance
  haveI : Finite b := Module.Finite.finite_basis B₀
  haveI : Finite (↥(b \ bJ) : Type u) := Finite.Set.subset b Set.diff_subset
  haveI : Finite (↥bJ : Type u) := Finite.Set.subset b hbJb
  letI : Fintype (↥(b \ bJ) : Type u) := Fintype.ofFinite _
  letI : Fintype (↥bJ : Type u) := Fintype.ofFinite _
  set r := Fintype.card (↥(b \ bJ) : Type u) with hr
  set n := Fintype.card (↥bJ : Type u) with hn
  let eR : (↥(b \ bJ) : Type u) ≃ Fin r := Fintype.equivFin _
  let eJ : (↥bJ : Type u) ≃ Fin n := Fintype.equivFin _
  let e' : Fin r ⊕ Fin n ≃ (b : Type u) :=
    ((Equiv.sumCongr eR.symm eJ.symm).trans (Equiv.sumComm _ _)).trans (Equiv.Set.sumDiffSubset hbJb)
  let yb : Fin r → A := fun i => ((eR.symm i : ↥(b \ bJ)) : A)
  let zb : Fin n → A := fun j => ((eJ.symm j : ↥bJ) : A)
  refine ⟨r, n, yb, zb, fun j => hbJJ (eJ.symm j).2, ⟨B₀.reindex e'.symm, fun i => ?_⟩, fun z hz => ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
    rcases i with i | j
    · simp [e', yb, v, Equiv.Set.sumDiffSubset_apply_inr]
    · simp [e', zb, v, Equiv.Set.sumDiffSubset_apply_inl]
  · have h1 : v z ∈ Submodule.span κ (v '' bJ) := hJspan ⟨z, hz, rfl⟩
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨eJ ⟨x, hx⟩, by simp [zb, v]⟩

theorem ker_lTensor_mapBaseChange_le_span {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (J : Ideal A) (κ : Type u) [Field κ] [Algebra (A ⧸ J) κ] [Algebra A κ] [IsScalarTower A (A ⧸ J) κ]
    (x : κ ⊗[A ⧸ J] ((A ⧸ J) ⊗[A] Ω[A⁄R]))
    (hx : LinearMap.lTensor κ (mapBaseChange R A (A ⧸ J)) x = 0) :
    x ∈ Submodule.span κ (Set.range fun z : J => (1 : κ) ⊗ₜ[A ⧸ J] ((1 : A ⧸ J) ⊗ₜ[A] D R A (z : A))) := by
  set B := A ⧸ J with hB
  set G := mapBaseChange R A B with hG
  have hGs : Function.Surjective G := mapBaseChange_surjective R A B Ideal.Quotient.mk_surjective
  have hex : Function.Exact (LinearMap.ker G).subtype G := LinearMap.exact_subtype_ker_map G
  have hexκ : Function.Exact (LinearMap.lTensor κ (LinearMap.ker G).subtype) (LinearMap.lTensor κ G) :=
    lTensor_exact (R := B) (M := LinearMap.ker G) (N := B ⊗[A] Ω[A⁄R]) (P := Ω[B⁄R]) κ hex hGs
  have hx' : x ∈ LinearMap.ker (LinearMap.lTensor κ G) := hx
  rw [hexκ.linearMap_ker_eq] at hx'
  obtain ⟨y, rfl⟩ := hx'
  clear hx

  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul c w =>
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    have hw : (w : B ⊗[A] Ω[A⁄R]) ∈ LinearMap.range (kerCotangentToTensor R A B) := by
      rw [← (exact_kerCotangentToTensor_mapBaseChange R A B Ideal.Quotient.mk_surjective).linearMap_ker_eq]
      exact w.2
    obtain ⟨t, ht⟩ := hw
    obtain ⟨z, rfl⟩ := Ideal.toCotangent_surjective _ t
    rw [kerCotangentToTensor_toCotangent] at ht
    rw [← ht]
    have hz : (z : A) ∈ J := by
      have hz2 : algebraMap A B (z : A) = 0 := z.2
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz2
    have : c ⊗ₜ[B] ((1 : B) ⊗ₜ[A] D R A (z : A)) = c • ((1 : κ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] D R A (z : A))) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩)

noncomputable def kaehlerEquivOfSurjective {R : Type u} [CommRing R] (k : Type u) [Field k] [Algebra R k]
    (hk : Function.Surjective (algebraMap R k)) (B : Type u) [CommRing B] [Algebra R B] [Algebra k B] [IsScalarTower R k B] :
    Ω[B⁄R] ≃ₗ[B] Ω[B⁄k] :=
  LinearEquiv.ofBijective (KaehlerDifferential.map R k B B) ⟨by
    haveI : Subsingleton Ω[k⁄R] := subsingleton_of_surjective R k hk
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map R k B x).mp hx
    clear hx
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | tmul b ω => rw [Subsingleton.elim ω 0, TensorProduct.tmul_zero, map_zero]
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, h₁, h₂, add_zero], KaehlerDifferential.map_surjective R k B⟩

theorem fibreBasis
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (k : Type u) [Field k] [Algebra R k] (hk : Function.Surjective (algebraMap R k))
    (J : Ideal A) [Algebra k (A ⧸ J)] [IsScalarTower R k (A ⧸ J)]
    (𝔭 : Ideal A) [𝔭.IsPrime] (𝔮 : Ideal (A ⧸ J)) [𝔮.IsPrime] (h𝔮 : 𝔮.comap (Ideal.Quotient.mk J) = 𝔭) :
    ∃ (r n : ℕ) (yb : Fin r → A) (zb : Fin n → A), (∀ j, zb j ∈ J) ∧
      (∃ b₀ : Module.Basis (Fin r ⊕ Fin n) 𝔭.ResidueField (𝔭.ResidueField ⊗[A] Ω[A⁄R]),
        ∀ i, b₀ i = (1 : 𝔭.ResidueField) ⊗ₜ[A] D R A (Sum.elim yb zb i)) ∧
      (∃ b₁ : Module.Basis (Fin r ⊕ Fin n) 𝔮.ResidueField (𝔮.ResidueField ⊗[A ⧸ J] ((A ⧸ J) ⊗[A] Ω[A⁄R])),
        ∀ i, b₁ i = (1 : 𝔮.ResidueField) ⊗ₜ[A ⧸ J] ((1 : A ⧸ J) ⊗ₜ[A] D R A (Sum.elim yb zb i))) ∧
      Module.finrank 𝔮.ResidueField (𝔮.ResidueField ⊗[A ⧸ J] Ω[(A ⧸ J)⁄k]) = r := by
  classical
  haveI : 𝔮.LiesOver 𝔭 := ⟨by rw [Ideal.under_def, ← h𝔮]; rfl⟩
  -- Mathlib v4.31: the localization algebra between primes is no longer an instance.
  letI := Localization.AtPrime.algebraOfLiesOver 𝔭 𝔮
  obtain ⟨r, n, yb, zb, hzb, ⟨b₀, hb₀⟩, hJ⟩ := exists_b0 (R := R) J 𝔭

  let e1 : 𝔮.ResidueField ⊗[𝔭.ResidueField] (𝔭.ResidueField ⊗[A] Ω[A⁄R]) ≃ₗ[𝔮.ResidueField] 𝔮.ResidueField ⊗[A] Ω[A⁄R] := TensorProduct.AlgebraTensorModule.cancelBaseChange A 𝔭.ResidueField 𝔮.ResidueField 𝔮.ResidueField Ω[A⁄R]
  let e2 : 𝔮.ResidueField ⊗[A] Ω[A⁄R] ≃ₗ[𝔮.ResidueField] 𝔮.ResidueField ⊗[(A ⧸ J)] ((A ⧸ J) ⊗[A] Ω[A⁄R]) := (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ J) 𝔮.ResidueField 𝔮.ResidueField Ω[A⁄R]).symm
  let b₁ : Module.Basis (Fin r ⊕ Fin n) 𝔮.ResidueField (𝔮.ResidueField ⊗[(A ⧸ J)] ((A ⧸ J) ⊗[A] Ω[A⁄R])) := (Algebra.TensorProduct.basis 𝔮.ResidueField b₀).map (e1.trans e2)
  have hb₁ : ∀ i, b₁ i = (1 : 𝔮.ResidueField) ⊗ₜ[(A ⧸ J)] ((1 : (A ⧸ J)) ⊗ₜ[A] D R A (Sum.elim yb zb i)) := by
    intro i
    simp only [b₁, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hb₀, LinearEquiv.trans_apply, e1, e2]
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
  refine ⟨r, n, yb, zb, hzb, ⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩, ?_⟩

  let G : 𝔮.ResidueField ⊗[(A ⧸ J)] ((A ⧸ J) ⊗[A] Ω[A⁄R]) →ₗ[𝔮.ResidueField] 𝔮.ResidueField ⊗[(A ⧸ J)] Ω[(A ⧸ J)⁄R] :=
    TensorProduct.AlgebraTensorModule.lTensor 𝔮.ResidueField 𝔮.ResidueField (mapBaseChange R A (A ⧸ J))
  have hGs : Function.Surjective G :=
    LinearMap.lTensor_surjective 𝔮.ResidueField (mapBaseChange_surjective R A (A ⧸ J) Ideal.Quotient.mk_surjective)

  have hK : LinearMap.ker G = Submodule.span 𝔮.ResidueField (Set.range (⇑b₁ ∘ Sum.inr)) := by
    apply le_antisymm
    · intro x hx
      have hx' := ker_lTensor_mapBaseChange_le_span (R := R) J 𝔮.ResidueField x hx
      refine Submodule.span_le.mpr ?_ hx'
      rintro _ ⟨z, rfl⟩

      let φ : 𝔭.ResidueField ⊗[A] Ω[A⁄R] →ₗ[𝔭.ResidueField] 𝔮.ResidueField ⊗[(A ⧸ J)] ((A ⧸ J) ⊗[A] Ω[A⁄R]) :=
        ((e1.trans e2).toLinearMap.restrictScalars 𝔭.ResidueField) ∘ₗ (TensorProduct.mk 𝔭.ResidueField 𝔮.ResidueField (𝔭.ResidueField ⊗[A] Ω[A⁄R]) 1)
      have hφ : ∀ a : A, φ ((1 : 𝔭.ResidueField) ⊗ₜ[A] D R A a) = (1 : 𝔮.ResidueField) ⊗ₜ[(A ⧸ J)] ((1 : (A ⧸ J)) ⊗ₜ[A] D R A a) := fun a => by
        simp only [φ, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
          LinearEquiv.trans_apply, e1, e2]
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
      have h1 := Submodule.mem_map_of_mem (f := φ) (hJ z z.2)
      rw [hφ, Submodule.map_span] at h1
      refine (Submodule.span_le.mpr ?_ : _ ≤ (Submodule.span 𝔮.ResidueField (Set.range (⇑b₁ ∘ Sum.inr))).restrictScalars 𝔭.ResidueField) h1
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [hφ]
      exact Submodule.subset_span ⟨j, by simp only [Function.comp_apply]; rw [hb₁]; rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show G (b₁ (Sum.inr j)) = 0
      rw [hb₁]
      show (1 : 𝔮.ResidueField) ⊗ₜ[(A ⧸ J)] (mapBaseChange R A (A ⧸ J) ((1 : (A ⧸ J)) ⊗ₜ[A] D R A (zb j))) = 0
      rw [mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
        show algebraMap A (A ⧸ J) (zb j) = 0 from (Ideal.Quotient.eq_zero_iff_mem.mpr (hzb j)), map_zero, TensorProduct.tmul_zero]
  have hfinK : Module.finrank 𝔮.ResidueField (LinearMap.ker G) = n := by
    rw [hK, finrank_span_eq_card (b₁.linearIndependent.comp Sum.inr Sum.inr_injective), Fintype.card_fin]
  have hfinW : Module.finrank 𝔮.ResidueField (𝔮.ResidueField ⊗[(A ⧸ J)] ((A ⧸ J) ⊗[A] Ω[A⁄R])) = r + n := by
    rw [Module.finrank_eq_card_basis b₁, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  haveI : Module.Finite 𝔮.ResidueField (𝔮.ResidueField ⊗[(A ⧸ J)] ((A ⧸ J) ⊗[A] Ω[A⁄R])) := Module.Finite.of_basis b₁
  have hrn := LinearMap.finrank_range_add_finrank_ker G
  rw [LinearMap.range_eq_top.mpr hGs, finrank_top, hfinK, hfinW] at hrn

  have eΩ : 𝔮.ResidueField ⊗[(A ⧸ J)] Ω[(A ⧸ J)⁄R] ≃ₗ[𝔮.ResidueField] 𝔮.ResidueField ⊗[(A ⧸ J)] Ω[(A ⧸ J)⁄k] :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl 𝔮.ResidueField 𝔮.ResidueField) (kaehlerEquivOfSurjective k hk (A ⧸ J))
  rw [← eΩ.finrank_eq]
  omega

end AnthropicSmoothChartResidue

