/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted 2026-10-09 from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_Algebra_exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span.lean
Upstream blob: ea5d63c725d50b880d4ad8dedc0bf5f2b2a9bd0e; donor lines 316–479.
The source is split at natural declarations with selected imports and ordinary
helper namespaces. Alias-only donor wrappers are omitted; full hypotheses and
mathematical arguments are retained. Current localization/order APIs are used.
See Anthropic/{LICENSE,NOTICE,NOS_SMOOTH_CHART_SOURCES.json}.
-/
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.TensorProduct.Basic

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace AnthropicSmoothChartQuotientFormal

theorem smul_cotangent_eq_zero {C : Type u} [CommRing C] (I : Ideal C) {x : C} (hx : x ∈ I) (t : I.Cotangent) :
    x • t = 0 := by
  obtain ⟨y, rfl⟩ := I.toCotangent_surjective t
  rw [← map_smul, ← LinearMap.mem_ker, Ideal.mem_toCotangent_ker]
  simpa [pow_two] using! Ideal.mul_mem_mul hx y.2

theorem formallySmooth_quotient_span_of_basis
    {R : Type u} [CommRing R] {C : Type u} [CommRing C] [Algebra R C] [Algebra.FormallySmooth R C]
    {r n : ℕ} (W : Fin r ⊕ Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hb : ∀ i, b i = D R C (W i)) :
    Algebra.FormallySmooth R (C ⧸ Ideal.span (Set.range (W ∘ Sum.inr))) := by
  classical
  set I : Ideal C := Ideal.span (Set.range (W ∘ Sum.inr)) with hI
  set K : Ideal C := RingHom.ker (algebraMap C (C ⧸ I)) with hK
  have hKI : K = I := by rw [hK, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  have hz : ∀ j, W (Sum.inr j) ∈ K := fun j => by rw [hKI]; exact Ideal.subset_span ⟨j, rfl⟩
  rw [Algebra.FormallySmooth.iff_split_injection (R := R) (P := C) (A := C ⧸ I) Ideal.Quotient.mk_surjective]

  let lam : Ω[C⁄R] →ₗ[C] K.Cotangent :=
    b.constr C (fun i => Sum.elim (fun _ => (0 : K.Cotangent)) (fun j => K.toCotangent ⟨W (Sum.inr j), hz j⟩) i)
  have hlam : ∀ i, lam (b i) = Sum.elim (fun _ => (0 : K.Cotangent)) (fun j => K.toCotangent ⟨W (Sum.inr j), hz j⟩) i :=
    fun i => b.constr_basis C _ i

  have key' : ∀ (y : C), y ∈ Submodule.span C (Set.range (W ∘ Sum.inr)) →
      ∀ hy : y ∈ K, lam (D R C y) = K.toCotangent ⟨y, hy⟩ := by
    intro y hy'
    induction hy' using Submodule.span_induction with
    | mem x hx =>
      intro hxK
      obtain ⟨j, rfl⟩ := hx
      rw [show D R C ((W ∘ Sum.inr) j) = b (Sum.inr j) from (hb _).symm, hlam]
      rfl
    | zero =>
      intro h0
      rw [map_zero, map_zero, show (⟨0, h0⟩ : K) = 0 from rfl, map_zero]
    | add x x' hx hx' ihx ihx' =>
      intro h
      have hxK : x ∈ K := by rw [hKI]; exact hx
      have hxK' : x' ∈ K := by rw [hKI]; exact hx'
      rw [map_add, map_add, ihx hxK, ihx' hxK', ← map_add]
      rfl
    | smul a x hx ihx =>
      intro h
      have hxK : x ∈ K := by rw [hKI]; exact hx
      have hD : D R C (a • x) = a • D R C x + x • D R C a := by rw [smul_eq_mul, Derivation.leibniz]
      rw [hD, map_add, map_smul, map_smul, ihx hxK, smul_cotangent_eq_zero K hxK, add_zero, ← map_smul]
      rfl
  have key : ∀ (y : C) (hy : y ∈ K), lam (D R C y) = K.toCotangent ⟨y, hy⟩ := fun y hy =>
    key' y (by rw [hKI] at hy; exact hy) hy

  let f : C →ₗ[C] (Ω[C⁄R] →ₗ[C] K.Cotangent) := LinearMap.toSpanSingleton C _ lam
  have hf : I ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun ω => ?_
    show (x • lam) ω = 0
    rw [LinearMap.smul_apply]
    exact smul_cotangent_eq_zero K (by rw [hKI]; exact hx) _
  let μ : (C ⧸ I) →ₗ[C] (Ω[C⁄R] →ₗ[C] K.Cotangent) := Submodule.liftQ (I.restrictScalars C) f hf
  let l : (C ⧸ I) ⊗[C] Ω[C⁄R] →ₗ[C] K.Cotangent := TensorProduct.lift μ
  refine ⟨l, ?_⟩
  apply LinearMap.ext
  intro t
  obtain ⟨y, rfl⟩ := K.toCotangent_surjective t
  rw [LinearMap.comp_apply, LinearMap.id_apply, kerCotangentToTensor_toCotangent]
  show TensorProduct.lift μ ((1 : C ⧸ I) ⊗ₜ[C] D R C (y : C)) = K.toCotangent y
  rw [TensorProduct.lift.tmul]
  have : μ (1 : C ⧸ I) = lam := by
    show μ (Submodule.Quotient.mk (1 : C)) = lam
    rw [show μ (Submodule.Quotient.mk (1 : C)) = f 1 from Submodule.liftQ_apply _ _ _]
    simp [f]
  rw [this, key y y.2]

end AnthropicSmoothChartQuotientFormal

namespace AnthropicSmoothChartQuotientSmooth

theorem quot_smooth
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C : Type u} [CommRing C] [Algebra R C] (hC : Algebra.IsStandardSmooth R C)
    {r n : ℕ} (W : Fin r ⊕ Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hb : ∀ i, b i = D R C (W i))
    (JC : Ideal C) (hJC : JC = Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr))))
    [Algebra (IsLocalRing.ResidueField R) (C ⧸ JC)] [IsScalarTower R (IsLocalRing.ResidueField R) (C ⧸ JC)] :
    Algebra.FiniteType (IsLocalRing.ResidueField R) (C ⧸ JC) ∧
    Algebra.Smooth (IsLocalRing.ResidueField R) (C ⧸ JC) := by
  classical
  haveI : Algebra.IsStandardSmooth R C := hC
  haveI : Algebra.Smooth R C := inferInstance
  set I : Ideal C := Ideal.span (Set.range (W ∘ Sum.inr)) with hI
  have hIJ : I ≤ JC := by
    rw [hJC]; exact Ideal.span_mono (Set.subset_insert _ _)

  haveI : Algebra.FormallySmooth R (C ⧸ I) := AnthropicSmoothChartQuotientFormal.formallySmooth_quotient_span_of_basis W b hb
  haveI : Algebra.FinitePresentation R (C ⧸ I) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  haveI : Algebra.Smooth R (C ⧸ I) := ⟨‹_›, ‹_›⟩

  have hk_surj : Function.Surjective (algebraMap R (IsLocalRing.ResidueField R)) := Ideal.Quotient.mk_surjective
  have hpizero : algebraMap R (IsLocalRing.ResidueField R) π = 0 := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff, hπ]
    exact Ideal.subset_span rfl
  haveI : Algebra.Smooth (IsLocalRing.ResidueField R) ((IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I)) := inferInstance

  let g : C ⧸ I →ₐ[R] C ⧸ JC := Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ R JC) (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ ha))
  let toF : (IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I) →ₐ[(IsLocalRing.ResidueField R)] C ⧸ JC :=
    Algebra.TensorProduct.lift (Algebra.ofId (IsLocalRing.ResidueField R) (C ⧸ JC)) g (fun _ _ => Commute.all _ _)
  let g' : C →ₐ[R] (IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I) := Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ R I)
  have hg' : ∀ a ∈ JC, g' a = 0 := by
    intro a ha
    rw [hJC] at ha
    have : JC ≤ RingHom.ker g'.toRingHom := by
      rw [hJC, Ideal.span_le]
      rintro x hx
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hx with rfl | ⟨j, rfl⟩
      · show (1 : (IsLocalRing.ResidueField R)) ⊗ₜ[R] (Ideal.Quotient.mk I (algebraMap R C π)) = 0
        rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hpizero, TensorProduct.zero_tmul]
      · show (1 : (IsLocalRing.ResidueField R)) ⊗ₜ[R] (Ideal.Quotient.mk I ((W ∘ Sum.inr) j)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), TensorProduct.tmul_zero]
    exact this (hJC ▸ ha)
  let inv : C ⧸ JC →ₐ[R] (IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I) := Ideal.Quotient.liftₐ JC g' hg'
  have hinv_to : ∀ x, inv (toF x) = x := by
    have : (inv.comp (toF.restrictScalars R)) = AlgHom.id R _ := by
      apply Algebra.TensorProduct.ext'
      intro a c
      obtain ⟨s, rfl⟩ := hk_surj a
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have hsplit : algebraMap R (IsLocalRing.ResidueField R) s ⊗ₜ[R] (Ideal.Quotient.mk I c) =
          algebraMap R ((IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I)) s *
            ((1 : (IsLocalRing.ResidueField R)) ⊗ₜ[R] Ideal.Quotient.mk I c) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
      congr 1
      rw [AlgHom.restrictScalars_apply]
      show inv (toF ((1 : (IsLocalRing.ResidueField R)) ⊗ₜ[R] (Ideal.Quotient.mk I c))) = _
      rw [Algebra.TensorProduct.lift_tmul]
      show inv (algebraMap (IsLocalRing.ResidueField R) (C ⧸ JC) 1 * g (Ideal.Quotient.mk I c)) = _
      rw [map_one, one_mul]
      rfl
    intro x
    exact congrArg (fun φ : (IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I) →ₐ[R] (IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I) => φ x) this
  have hto_surj : Function.Surjective toF := by
    intro y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨(1 : (IsLocalRing.ResidueField R)) ⊗ₜ[R] Ideal.Quotient.mk I c, ?_⟩
    rw [Algebra.TensorProduct.lift_tmul]
    show algebraMap (IsLocalRing.ResidueField R) (C ⧸ JC) 1 * g (Ideal.Quotient.mk I c) = _
    rw [map_one, one_mul]
    rfl
  have hto_inj : Function.Injective toF := fun x y hxy => by
    rw [← hinv_to x, ← hinv_to y, hxy]
  let e : (IsLocalRing.ResidueField R) ⊗[R] (C ⧸ I) ≃ₐ[(IsLocalRing.ResidueField R)] C ⧸ JC := AlgEquiv.ofBijective toF ⟨hto_inj, hto_surj⟩
  haveI : Algebra.FormallySmooth (IsLocalRing.ResidueField R) (C ⧸ JC) := Algebra.FormallySmooth.of_equiv e
  haveI : Algebra.FinitePresentation (IsLocalRing.ResidueField R) (C ⧸ JC) := Algebra.FinitePresentation.equiv e
  exact ⟨inferInstance, ⟨‹_›, ‹_›⟩⟩

end AnthropicSmoothChartQuotientSmooth

