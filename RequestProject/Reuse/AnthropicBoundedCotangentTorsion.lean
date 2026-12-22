/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_NeronModelInfra_exists_forall_smoothnessDefect_le_of_smooth_pullback_snd.lean
Upstream blob: 7cdb680330196dc9c452d3d7b15ee1c79fac583b.
Modified 2026-10-09: split the algebra and geometry proof at the original
section boundary, selected existing imports, and renamed the helper namespace.
No mathematical hypotheses have been added.
See Anthropic/{LICENSE,NOTICE,NOS_UNIFORM_DEFECT_BOUND.md}.
-/
import RequestProject.Reuse.MathlibDVRQuotientLength
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.NormNum

set_option autoImplicit false
universe u v w
open TensorProduct IsLocalRing
noncomputable section

namespace AnthropicNeronSmootheningBound

section TorsionExponent

variable {S : Type u} [CommRing S] [IsDomain S]
variable {F₁ : Type v} {F₀ : Type w} [AddCommGroup F₁] [Module S F₁] [AddCommGroup F₀] [Module S F₀]

theorem smul_eq_zero_of_mem_torsion_of_comp_comp_eq_smul [Module.IsTorsionFree S F₀]
    (N : F₁ →ₗ[S] F₀) (H : F₀ →ₗ[S] F₁) (r : S) (hH : N ∘ₗ H ∘ₗ N = r • N)
    (x : F₀ ⧸ LinearMap.range N) (hx : x ∈ Submodule.torsion S (F₀ ⧸ LinearMap.range N)) :
    r • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨s, hs⟩, hsx⟩ := (Submodule.mem_torsion_iff _).mp hx

  have hsx' : (s : S) • x ∈ LinearMap.range N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hsx
  obtain ⟨y, hy⟩ := hsx'

  have key : s • (r • x - N (H x)) = 0 := by
    have h1 : N (H (N y)) = r • N y := by
      have := congrArg (fun φ => φ y) hH
      simpa using! this
    rw [smul_sub, smul_comm s r x, ← hy, ← h1, hy, LinearMap.map_smul, LinearMap.map_smul]
    exact sub_self _
  have hs0 : (s : S) ≠ 0 := nonZeroDivisors.ne_zero hs
  have : r • x - N (H x) = 0 := by
    rcases smul_eq_zero.mp key with h | h
    · exact absurd h hs0
    · exact h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨H x, (sub_eq_zero.mp this).symm⟩

end TorsionExponent

section LengthBound

variable {S : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

theorem length_quotient_span_pow (ϖ : S) (hϖ : Irreducible ϖ) (c : ℕ) :
    Module.length S (S ⧸ Ideal.span {ϖ ^ c}) = c := by
  have : Ideal.span {ϖ ^ c} = maximalIdeal S ^ c := by
    rw [← Ideal.span_singleton_pow, hϖ.maximalIdeal_eq]
  rw [this]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal S c

variable {C : Type v} [AddCommGroup C] [Module S C]

omit [IsDiscreteValuationRing S] in

theorem torsion_inf_pow_smul_eq_bot (ϖ : S) (c : ℕ)
    (hkill : ∀ x ∈ Submodule.torsion S C, ϖ ^ c • x = 0) :
    Submodule.torsion S C ⊓ (Ideal.span {ϖ ^ c} • ⊤ : Submodule S C) = ⊥ := by
  rw [eq_bot_iff]
  rintro t ⟨ht, ht'⟩
  rw [Submodule.mem_bot]
  rw [Submodule.ideal_span_singleton_smul, SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists] at ht'
  obtain ⟨y, -, rfl⟩ := ht'

  by_cases hc : ϖ ^ c = 0
  · simp [hc]
  have hy : y ∈ Submodule.torsion S C := by
    obtain ⟨⟨s, hs⟩, hsy⟩ := (Submodule.mem_torsion_iff _).mp ht
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨s * ϖ ^ c, ?_⟩, ?_⟩
    · exact mul_mem_nonZeroDivisors.mpr ⟨hs, mem_nonZeroDivisors_of_ne_zero hc⟩
    · change (s * ϖ ^ c) • y = 0
      rw [mul_smul]; exact hsy
  exact hkill y hy

theorem length_torsion_le (ϖ : S) (hϖ : Irreducible ϖ) (c n : ℕ)
    (g : (Fin n → S) →ₗ[S] C) (hg : Function.Surjective g)
    (hkill : ∀ x ∈ Submodule.torsion S C, ϖ ^ c • x = 0) :
    Module.length S (Submodule.torsion S C) ≤ (n * c : ℕ) := by
  classical
  set I : Ideal S := Ideal.span {ϖ ^ c} with hI

  have hinj : Function.Injective ((I • (⊤ : Submodule S C)).mkQ ∘ₗ (Submodule.torsion S C).subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro t ht
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ht
    have : (t : C) ∈ Submodule.torsion S C ⊓ (I • ⊤ : Submodule S C) := ⟨t.2, ht⟩
    rw [torsion_inf_pow_smul_eq_bot ϖ c hkill, Submodule.mem_bot] at this
    exact (Submodule.mem_bot S).mpr (Subtype.ext this)
  have h1 := Module.length_le_of_injective _ hinj

  let m : Fin n → C ⧸ (I • (⊤ : Submodule S C)) := fun i => Submodule.Quotient.mk (g (Pi.single i 1))
  have hm : ∀ i, I ≤ LinearMap.ker (LinearMap.toSpanSingleton S _ (m i)) := by
    intro i r hr
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    change r • Submodule.Quotient.mk _ = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let φ : Fin n → ((S ⧸ I) →ₗ[S] C ⧸ (I • (⊤ : Submodule S C))) := fun i => I.liftQ _ (hm i)
  let ψ : (Fin n → S ⧸ I) →ₗ[S] C ⧸ (I • (⊤ : Submodule S C)) := ∑ i, φ i ∘ₗ LinearMap.proj i
  have hφ : ∀ (i : Fin n) (s : S), φ i (Submodule.Quotient.mk s) = s • m i := by
    intro i s
    simp only [φ, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
  have hψv : ∀ v : Fin n → S, ψ (fun i => Submodule.Quotient.mk (v i)) = Submodule.Quotient.mk (g v) := by
    intro v
    have hv : v = ∑ i, v i • (Pi.single i (1 : S) : Fin n → S) := by
      ext j; simp [Pi.single_apply, Finset.sum_apply]
    simp only [ψ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, hφ, m]
    conv_rhs => rw [hv, map_sum]
    rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨v, rfl⟩ := ((Submodule.mkQ_surjective _).comp hg) z
    exact ⟨fun i => Submodule.Quotient.mk (v i), by rw [hψv]; rfl⟩
  have h2 := Module.length_le_of_surjective _ hψ
  have h3 : Module.length S (Fin n → S ⧸ I) = (n * c : ℕ) := by
    rw [Module.length_pi_of_fintype]
    have : Module.length S (S ⧸ I) = c := length_quotient_span_pow ϖ hϖ c
    rw [this]
    simp
  calc Module.length S (Submodule.torsion S C)
      ≤ Module.length S (C ⧸ (I • (⊤ : Submodule S C))) := h1
    _ ≤ Module.length S (Fin n → S ⧸ I) := h2
    _ = (n * c : ℕ) := h3

end LengthBound

section GeneralizedInverse

open TensorProduct

variable {A : Type u} [CommRing A]

theorem exists_comp_comp_eq_self_of_projective_coker
    {F₁ : Type v} {F₀ : Type w} [AddCommGroup F₁] [Module A F₁] [AddCommGroup F₀] [Module A F₀]
    [Module.Projective A F₀] (N : F₁ →ₗ[A] F₀)
    [Module.Projective A (F₀ ⧸ LinearMap.range N)] :
    ∃ H : F₀ →ₗ[A] F₁, N ∘ₗ H ∘ₗ N = N := by
  set q : F₀ →ₗ[A] F₀ ⧸ LinearMap.range N := (LinearMap.range N).mkQ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q (LinearMap.id) (Submodule.mkQ_surjective _)

  set e : F₀ →ₗ[A] F₀ := LinearMap.id - s ∘ₗ q
  have he : ∀ y, e y ∈ LinearMap.range N := by
    intro y
    have : q (e y) = 0 := by
      simp only [e, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      have := congrArg (fun φ => φ (q y)) hs
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, sub_self]
    rwa [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  have heN : ∀ z, e (N z) = N z := by
    intro z
    simp only [e, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    have : q (N z) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨z, rfl⟩
    rw [this, map_zero, sub_zero]
  let e' : F₀ →ₗ[A] LinearMap.range N := LinearMap.codRestrict _ e he
  obtain ⟨H, hH⟩ := Module.projective_lifting_property N.rangeRestrict e' N.surjective_rangeRestrict
  refine ⟨H, ?_⟩
  ext z
  have := congrArg (fun φ => ((φ (N z) : LinearMap.range N) : F₀)) hH
  simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, e'] at this
  simp only [LinearMap.comp_apply]
  rw [this, heN]

variable (π : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away π B]

noncomputable def baseChangeCokerEquiv (Q : Type u) [CommRing Q] [Algebra A Q]
    {F₁ : Type v} {F₀ : Type w} [AddCommGroup F₁] [Module A F₁] [AddCommGroup F₀] [Module A F₀]
    (N : F₁ →ₗ[A] F₀) :
    ((Q ⊗[A] F₀) ⧸ LinearMap.range (N.baseChange Q)) ≃ₗ[Q] Q ⊗[A] (F₀ ⧸ LinearMap.range N) := by
  refine (LinearMap.range (N.baseChange Q)).quotEquivOfEq _ ?_ ≪≫ₗ
    ((LinearMap.range N).mkQ.baseChange Q).quotKerEquivOfSurjective ?_
  ·
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have : (LinearMap.range N).mkQ ∘ₗ N = 0 := by ext; simp
      rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
    · intro x hx
      have hx' : x ∈ LinearMap.ker (((LinearMap.range N).mkQ).lTensor Q) := hx
      rw [lTensor_mkQ] at hx'
      obtain ⟨y, rfl⟩ := hx'
      obtain ⟨w, rfl⟩ := (LinearMap.lTensor_surjective Q N.surjective_rangeRestrict) y
      refine ⟨w, ?_⟩
      change (N.lTensor Q) w = _
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl
  · exact LinearMap.lTensor_surjective Q (Submodule.mkQ_surjective _)

end GeneralizedInverse

section ClearDenominators

open TensorProduct

variable {A : Type u} [CommRing A] (π : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away π B]

theorem exists_pow_smul_eq_zero_of_baseChange_eq_zero {n m : ℕ}
    (D : (Fin m → A) →ₗ[A] (Fin n → A)) (hD : D.baseChange B = 0) :
    ∃ k : ℕ, (π ^ k) • D = 0 := by
  classical

  have hentry : ∀ i j, algebraMap A B (LinearMap.toMatrix (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n)) D i j)
      = 0 := by
    intro i j
    have h := LinearMap.toMatrix_baseChange (A := B) D (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n))
    have := congrArg (fun M => M i j) h
    simp only [hD, map_zero, Matrix.zero_apply, Matrix.map_apply] at this
    exact this.symm
  have hk : ∀ ij : Fin n × Fin m, ∃ k : ℕ, π ^ k *
      LinearMap.toMatrix (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n)) D ij.1 ij.2 = 0 := by
    intro ij
    obtain ⟨⟨b, hb⟩, hb'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers π) B _).mp (hentry ij.1 ij.2)
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hb
    exact ⟨k, hb'⟩
  choose k hk using hk
  refine ⟨∑ ij, k ij, ?_⟩
  apply (LinearMap.toMatrix (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n))).injective
  rw [map_smul, map_zero]
  ext i j
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  have hle : k (i, j) ≤ ∑ ij, k ij := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, add_comm, pow_add, mul_assoc, hk (i, j), mul_zero]

theorem exists_pow_smul_eq_baseChange {n m : ℕ}
    (H : (B ⊗[A] (Fin n → A)) →ₗ[B] (B ⊗[A] (Fin m → A))) :
    ∃ (c : ℕ) (H₀ : (Fin n → A) →ₗ[A] (Fin m → A)), H₀.baseChange B = (algebraMap A B (π ^ c)) • H := by
  classical
  let bn := Algebra.TensorProduct.basis B (Pi.basisFun A (Fin n))
  let bm := Algebra.TensorProduct.basis B (Pi.basisFun A (Fin m))
  let M : Matrix (Fin m) (Fin n) B := LinearMap.toMatrix bn bm H
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers π)
    (fun ij : Fin m × Fin n => M ij.1 ij.2)
  obtain ⟨c, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hb
  choose a ha using fun ij : Fin m × Fin n => hint ij
  let M₀ : Matrix (Fin m) (Fin n) A := fun i j => a (i, j)
  refine ⟨c, Matrix.toLin (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin m)) M₀, ?_⟩
  apply (LinearMap.toMatrix bn bm).injective
  rw [LinearMap.toMatrix_baseChange, LinearMap.toMatrix_toLin, map_smul]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, M₀]
  rw [ha (i, j)]
  simp [M, Algebra.smul_def]

theorem exists_comp_comp_eq_pow_smul {n m : ℕ}
    (N : (Fin m → A) →ₗ[A] (Fin n → A))
    [Module.Projective B (B ⊗[A] ((Fin n → A) ⧸ LinearMap.range N))] :
    ∃ (c : ℕ) (H : (Fin n → A) →ₗ[A] (Fin m → A)), N ∘ₗ H ∘ₗ N = (π ^ c) • N := by
  classical
  haveI : Module.Projective B ((B ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange B)) :=
    Module.Projective.of_equiv (baseChangeCokerEquiv B N).symm
  obtain ⟨HB, hHB⟩ := exists_comp_comp_eq_self_of_projective_coker (A := B) (N.baseChange B)
  obtain ⟨c, H₀, hH₀⟩ := exists_pow_smul_eq_baseChange π B HB

  have hz : (N ∘ₗ H₀ ∘ₗ N - (π ^ c) • N).baseChange B = 0 := by
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_comp, hH₀,
      LinearMap.baseChange_smul, LinearMap.smul_comp, LinearMap.comp_smul, hHB, algebraMap_smul]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply]
    exact sub_self _
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_of_baseChange_eq_zero π B _ hz
  refine ⟨k + c, (π ^ k) • H₀, ?_⟩
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hk
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hk]

end ClearDenominators

section Core

open TensorProduct

theorem length_torsion_eq_of_equiv {S : Type u} [CommRing S] {M : Type v} {M' : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') :
    Module.length S (Submodule.torsion S M) = Module.length S (Submodule.torsion S M') := by
  have : (Submodule.torsion S M).map (e : M →ₗ[S] M') = Submodule.torsion S M' := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      refine ⟨a, ?_⟩
      change (a : S) • (e : M →ₗ[S] M') x = 0
      change (a : S) • x = 0 at ha
      rw [← map_smul, ha, map_zero]
    · rintro ⟨a, ha⟩
      refine ⟨e.symm y, ⟨a, ?_⟩, by simp⟩
      change (a : S) • e.symm y = 0
      change (a : S) • y = 0 at ha
      rw [← map_smul, ha, map_zero]
  rw [← this]
  exact (e.submoduleMap (Submodule.torsion S M)).length_eq

theorem exists_bound_length_torsion_baseChange_kaehlerDifferential
    {R : Type u} [CommRing R] [IsNoetherianRing R] (π : R)
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away (algebraMap R A π) B]
    [Module.Projective B (B ⊗[A] Ω[A⁄R])] :
    ∃ C : ℕ, ∀ (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra A S],
      Irreducible (algebraMap A S (algebraMap R A π)) →
      Module.length S (Submodule.torsion S (S ⊗[A] Ω[A⁄R])) ≤ C := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  haveI : Module.FinitePresentation A Ω[A⁄R] := Module.finitePresentation_of_finite A _
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin A Ω[A⁄R]
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  let N : (Fin m → A) →ₗ[A] (Fin n → A) := Fintype.linearCombination A s
  have hN : LinearMap.range N = K := by rw [Fintype.range_linearCombination, hs]

  let eN : ((Fin n → A) ⧸ LinearMap.range N) ≃ₗ[A] Ω[A⁄R] :=
    (Submodule.quotEquivOfEq _ _ hN).trans e.symm
  haveI : Module.Projective B (B ⊗[A] ((Fin n → A) ⧸ LinearMap.range N)) :=
    Module.Projective.of_equiv (eN.baseChange A B _ _ ).symm
  obtain ⟨c, H, hH⟩ := exists_comp_comp_eq_pow_smul (algebraMap R A π) B N
  refine ⟨n * c, fun S _ _ _ _ hπ => ?_⟩

  set ϖ : S := algebraMap A S (algebraMap R A π) with hϖ
  have hHS : N.baseChange S ∘ₗ H.baseChange S ∘ₗ N.baseChange S = (ϖ ^ c) • N.baseChange S := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hH, LinearMap.baseChange_smul]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hϖ, ← map_pow (algebraMap A S), algebraMap_smul (A := S)]
  have hkill : ∀ x ∈ Submodule.torsion S ((S ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange S)),
      ϖ ^ c • x = 0 :=
    fun x hx => smul_eq_zero_of_mem_torsion_of_comp_comp_eq_smul _ _ _ hHS x hx

  let g : (Fin n → S) →ₗ[S] (S ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange S) :=
    (LinearMap.range (N.baseChange S)).mkQ ∘ₗ (TensorProduct.piScalarRight A S S (Fin n)).symm.toLinearMap
  have hg : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp (TensorProduct.piScalarRight A S S (Fin n)).symm.surjective
  have hle := length_torsion_le ϖ hπ c n g hg hkill

  have eS : ((S ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange S)) ≃ₗ[S] S ⊗[A] Ω[A⁄R] :=
    (baseChangeCokerEquiv S N).trans (eN.baseChange A S _ _)
  rw [← length_torsion_eq_of_equiv eS]
  exact hle

end Core


end AnthropicNeronSmootheningBound

end
