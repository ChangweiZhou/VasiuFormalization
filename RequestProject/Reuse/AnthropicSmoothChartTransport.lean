/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted 2026-10-09 from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_Algebra_exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span.lean
Upstream blob: ea5d63c725d50b880d4ad8dedc0bf5f2b2a9bd0e; donor lines 617–812.
The source is split at natural declarations with selected imports and ordinary
helper namespaces. Alias-only donor wrappers are omitted; full hypotheses and
mathematical arguments are retained. Current localization/order APIs are used.
See Anthropic/{LICENSE,NOTICE,NOS_SMOOTH_CHART_SOURCES.json}.
-/
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Basic

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace AnthropicSmoothChartData

theorem linearIndependent_of_semilinear
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module R₁ M₁] [Module R₂ M₂] (σ : R₁ →+* R₂) (hσ : Function.Injective σ)
    (j : M₁ →+ M₂) (hj : ∀ (r : R₁) (m : M₁), j (r • m) = σ r • j m)
    {ι : Type*} (v : ι → M₁) (hv : LinearIndependent R₂ (j ∘ v)) : LinearIndependent R₁ v := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  have h := congrArg j hg
  rw [map_sum, map_zero] at h
  simp_rw [hj] at h
  have := hv s (fun i => σ (g i)) (by simpa using! h) i hi
  exact hσ ((show σ (g i) = 0 from this).trans (map_zero σ).symm)

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem finalTransport
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) {A : Type u} [CommRing A] [Algebra R A]
    (J : Ideal A) (𝔭 : Ideal A) [𝔭.IsPrime]
    {r n : ℕ} (yb : Fin r → A) (zb : Fin n → A)
    (g₁ : A) (hg₁ : g₁ ∉ 𝔭) (C : Type u) [CommRing C] [Algebra R C]
    [Algebra C (Localization.Away g₁)] [IsScalarTower R C (Localization.Away g₁)]
    (hCstd : Algebra.IsStandardSmooth R C) (hθ : Function.Surjective (algebraMap C (Localization.Away g₁)))
    (W : Fin r ⊕ Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hW : ∀ i, algebraMap C (Localization.Away g₁) (W i) = algebraMap A (Localization.Away g₁) (Sum.elim yb zb i))
    (hb : ∀ i, b i = D R C (W i))
    (c : C) (a : A) (ha : a ∉ 𝔭) (hca : algebraMap C (Localization.Away g₁) c = algebraMap A (Localization.Away g₁) a)
    (hIdeal : (Ideal.comap (algebraMap C (Localization.Away g₁)) (J.map (algebraMap A (Localization.Away g₁)))).map
        (algebraMap C (Localization.Away c)) =
      (Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr)))).map (algebraMap C (Localization.Away c)))
    (g₂ : A) (hg₂a : g₂ ∣ a)
    (hlinS : ∀ (S : Type u) [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
      (M : Submonoid A) [IsLocalization M S],
      IsUnit (algebraMap A S g₂) →
      LinearIndependent (S ⧸ J.map (algebraMap A S))
        fun j : Fin n => (1 : S ⧸ J.map (algebraMap A S)) ⊗ₜ[S] D R S (algebraMap A S (zb j))) :
    ∃ (g : A) (_ : g ∉ 𝔭) (r n : ℕ) (C : Type u) (_ : CommRing C) (_ : Algebra R C)
      (_ : Algebra C (Localization.Away g)) (_ : IsScalarTower R C (Localization.Away g)),
      Algebra.Smooth R C ∧ Function.Surjective (algebraMap C (Localization.Away g)) ∧
      ∃ (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R]),
        (∀ i, b (Sum.inl i) = D R C (y i)) ∧ (∀ j, b (Sum.inr j) = D R C (z j)) ∧
        Ideal.comap (algebraMap C (Localization.Away g)) (J.map (algebraMap A (Localization.Away g))) =
          Ideal.span (insert (algebraMap R C π) (Set.range z)) ∧
        LinearIndependent (C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z)))
          fun j : Fin n => (1 : C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z))) ⊗ₜ[C]
            D R (Localization.Away g) (algebraMap C (Localization.Away g) (z j)) := by
  classical

  let θ : C →ₐ[R] (Localization.Away g₁) := ⟨algebraMap C (Localization.Away g₁), fun r' => (IsScalarTower.algebraMap_apply R C (Localization.Away g₁) r').symm⟩
  haveI hAwayθc : IsLocalization.Away (θ c) (Localization.Away (algebraMap A (Localization.Away g₁) a)) := by
    change IsLocalization.Away (algebraMap C (Localization.Away g₁) c) (Localization.Away (algebraMap A (Localization.Away g₁) a)); rw [hca]; infer_instance
  let φT : (Localization.Away c) →ₐ[R] (Localization.Away (algebraMap A (Localization.Away g₁) a)) := IsLocalization.Away.mapₐ (Localization.Away c) (Localization.Away (algebraMap A (Localization.Away g₁) a)) θ c
  have hφT_surj : Function.Surjective φT := IsLocalization.Away.mapₐ_surjective_of_surjective c hθ
  have hφT_apply : ∀ x : C, φT (algebraMap C (Localization.Away c) x) = algebraMap (Localization.Away g₁) (Localization.Away (algebraMap A (Localization.Away g₁) a)) (algebraMap C (Localization.Away g₁) x) := by
    intro x
    rw [IsLocalization.Away.mapₐ_apply]
    exact IsLocalization.map_eq _ _

  let e : (Localization.Away (algebraMap A (Localization.Away g₁) a)) ≃ₐ[A] (Localization.Away (g₁ * a)) := IsLocalization.algEquiv (Submonoid.powers (g₁ * a)) (Localization.Away (algebraMap A (Localization.Away g₁) a)) (Localization.Away (g₁ * a))

  let φ : (Localization.Away c) →+* (Localization.Away (g₁ * a)) := (e : (Localization.Away (algebraMap A (Localization.Away g₁) a)) →+* (Localization.Away (g₁ * a))).comp φT.toRingHom
  letI iCSg : Algebra (Localization.Away c) (Localization.Away (g₁ * a)) := φ.toAlgebra
  have hφ_alg : ∀ x : (Localization.Away c), algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) x = e (φT x) := fun _ => rfl
  have hφC : ∀ x : C, algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) (algebraMap C (Localization.Away c) x) = e (algebraMap (Localization.Away g₁) (Localization.Away (algebraMap A (Localization.Away g₁) a)) (algebraMap C (Localization.Away g₁) x)) := by
    intro x; rw [hφ_alg, hφT_apply]
  have heA₁ : ∀ y : A, e (algebraMap (Localization.Away g₁) (Localization.Away (algebraMap A (Localization.Away g₁) a)) (algebraMap A (Localization.Away g₁) y)) = algebraMap A (Localization.Away (g₁ * a)) y := by
    intro y
    rw [← IsScalarTower.algebraMap_apply A (Localization.Away g₁) (Localization.Away (algebraMap A (Localization.Away g₁) a))]
    exact e.commutes y
  haveI : IsScalarTower R (Localization.Away c) (Localization.Away (g₁ * a)) := IsScalarTower.of_algebraMap_eq' (by
    ext r'
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R C (Localization.Away c), hφC,
      ← IsScalarTower.algebraMap_apply R C (Localization.Away g₁), IsScalarTower.algebraMap_apply R A (Localization.Away g₁), heA₁,
      IsScalarTower.algebraMap_apply R A (Localization.Away (g₁ * a))])

  haveI : Algebra.IsStandardSmooth R C := hCstd
  haveI : Algebra.IsStandardSmooth C (Localization.Away c) := Algebra.IsStandardSmooth.localization_away c
  haveI : Algebra.IsStandardSmooth R (Localization.Away c) := Algebra.IsStandardSmooth.trans R C (Localization.Away c)
  have hCsm : Algebra.Smooth R (Localization.Away c) := inferInstance

  have hsurj : Function.Surjective (algebraMap (Localization.Away c) (Localization.Away (g₁ * a))) := by
    intro s; obtain ⟨t, rfl⟩ := e.surjective s; obtain ⟨x, rfl⟩ := hφT_surj t; exact ⟨x, rfl⟩

  let z' : Fin n → (Localization.Away c) := fun j => algebraMap C (Localization.Away c) (W (Sum.inr j))

  let b' : Module.Basis (Fin r ⊕ Fin n) (Localization.Away c) Ω[(Localization.Away c)⁄R] :=
    b.ofIsLocalizedModule (Localization.Away c) (Submonoid.powers c) (KaehlerDifferential.map R R C (Localization.Away c))
  have hb' : ∀ i, b' i = D R (Localization.Away c) (algebraMap C (Localization.Away c) (W i)) := by
    intro i
    rw [Module.Basis.ofIsLocalizedModule_apply, hb, KaehlerDifferential.map_D]

  have hz'S : ∀ j, algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) (z' j) = algebraMap A (Localization.Away (g₁ * a)) (zb j) := by
    intro j; change algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) (algebraMap C (Localization.Away c) (W (Sum.inr j))) = _; rw [hφC, hW, Sum.elim_inr, heA₁]

  have hspan_map : (Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr)))).map (algebraMap C (Localization.Away c)) =
      Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z')) := by
    rw [Ideal.map_span, Set.image_insert_eq, ← Set.range_comp, ← IsScalarTower.algebraMap_apply R C (Localization.Away c)]
    rfl
  have hmapJ : (J.map (algebraMap A (Localization.Away g₁))).map ((e : (Localization.Away (algebraMap A (Localization.Away g₁) a)) →+* (Localization.Away (g₁ * a))).comp (algebraMap (Localization.Away g₁) (Localization.Away (algebraMap A (Localization.Away g₁) a)))) =
      J.map (algebraMap A (Localization.Away (g₁ * a))) := by
    rw [Ideal.map_map]; congr 1; ext y; exact heA₁ y
  have hmem_e : ∀ (I : Ideal (Localization.Away (algebraMap A (Localization.Away g₁) a))) (y : (Localization.Away (algebraMap A (Localization.Away g₁) a))), e y ∈ I.map (e : (Localization.Away (algebraMap A (Localization.Away g₁) a)) →+* (Localization.Away (g₁ * a))) → y ∈ I := by
    intro I y hy
    have h := Ideal.mem_map_of_mem (e.symm : (Localization.Away (g₁ * a)) →+* (Localization.Away (algebraMap A (Localization.Away g₁) a))) hy
    rw [Ideal.map_map] at h
    have hcomp : (e.symm : (Localization.Away (g₁ * a)) →+* (Localization.Away (algebraMap A (Localization.Away g₁) a))).comp (e : (Localization.Away (algebraMap A (Localization.Away g₁) a)) →+* (Localization.Away (g₁ * a))) = RingHom.id _ := by
      ext t; simp
    rw [hcomp, Ideal.map_id] at h
    simpa using! h
  have hJC' : Ideal.comap (algebraMap (Localization.Away c) (Localization.Away (g₁ * a))) (J.map (algebraMap A (Localization.Away (g₁ * a)))) =
      Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z')) := by
    rw [← hspan_map, ← hIdeal]
    apply le_antisymm
    · intro x' hx'
      rw [Ideal.mem_comap] at hx'
      obtain ⟨m, x, hmx⟩ := IsLocalization.Away.surj c x'
      have h1 : algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) (algebraMap C (Localization.Away c) x) ∈ J.map (algebraMap A (Localization.Away (g₁ * a))) := by
        rw [← hmx, map_mul, map_pow]
        exact Ideal.mul_mem_right _ _ hx'
      rw [hφC, ← hmapJ, ← Ideal.map_map] at h1
      have h2 := hmem_e _ _ h1
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (algebraMap A (Localization.Away g₁) a))] at h2
      obtain ⟨_, ⟨m', rfl⟩, hm'⟩ := h2
      beta_reduce at hm'
      rw [← hca, ← map_pow, ← map_mul] at hm'
      have h3 : c ^ m' * x ∈ Ideal.comap (algebraMap C (Localization.Away g₁)) (J.map (algebraMap A (Localization.Away g₁))) := by
        rw [Ideal.mem_comap]; exact hm'
      have h4 := Ideal.mem_map_of_mem (algebraMap C (Localization.Away c)) h3
      rw [map_mul, map_pow] at h4
      have hcu : IsUnit (algebraMap C (Localization.Away c) c ^ m') := (IsLocalization.Away.algebraMap_isUnit c).pow m'
      rw [Ideal.unit_mul_mem_iff_mem _ hcu] at h4
      have hcu' : IsUnit (algebraMap C (Localization.Away c) c ^ m) := (IsLocalization.Away.algebraMap_isUnit c).pow m
      rw [← Ideal.unit_mul_mem_iff_mem _ hcu', mul_comm, hmx]
      exact h4
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_comap, hφC, ← hmapJ, ← Ideal.map_map]
      apply Ideal.mem_map_of_mem
      apply Ideal.mem_map_of_mem
      rw [Ideal.mem_comap] at hx
      exact hx

  have hg₂unit : IsUnit (algebraMap A (Localization.Away (g₁ * a)) g₂) :=
    IsLocalization.Away.isUnit_of_dvd (g₁ * a) (hg₂a.trans (Dvd.intro_left g₁ rfl))
  have hlin0 := hlinS (Localization.Away (g₁ * a)) (Submonoid.powers (g₁ * a)) hg₂unit
  have hlin : LinearIndependent ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z')))
      fun j : Fin n => (1 : (Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) ⊗ₜ[(Localization.Away c)]
        D R (Localization.Away (g₁ * a)) (algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) (z' j)) := by
    have hle : Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z')) ≤ (J.map (algebraMap A (Localization.Away (g₁ * a)))).comap (algebraMap (Localization.Away c) (Localization.Away (g₁ * a))) :=
      hJC'.symm.le
    let σ : ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) →+* ((Localization.Away (g₁ * a)) ⧸ J.map (algebraMap A (Localization.Away (g₁ * a)))) :=
      Ideal.quotientMap (J.map (algebraMap A (Localization.Away (g₁ * a)))) (algebraMap (Localization.Away c) (Localization.Away (g₁ * a))) hle
    have hσmk : ∀ x : (Localization.Away c), σ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) x) :=
      fun x => Ideal.quotientMap_mk
    have hσ : Function.Injective σ := Ideal.quotientMap_injective' hJC'.le

    let j0 : ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) →+ (Ω[(Localization.Away (g₁ * a))⁄R] →+ (((Localization.Away (g₁ * a)) ⧸ J.map (algebraMap A (Localization.Away (g₁ * a)))) ⊗[(Localization.Away (g₁ * a))] Ω[(Localization.Away (g₁ * a))⁄R])) :=
      { toFun := fun x => (TensorProduct.mk (Localization.Away (g₁ * a)) ((Localization.Away (g₁ * a)) ⧸ J.map (algebraMap A (Localization.Away (g₁ * a)))) Ω[(Localization.Away (g₁ * a))⁄R] (σ x)).toAddMonoidHom
        map_zero' := by ext ω; simp
        map_add' := fun x y => by ext ω; simp }
    have hj0 : ∀ x ω, j0 x ω = σ x ⊗ₜ[(Localization.Away (g₁ * a))] ω := fun _ _ => rfl
    let j : ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) ⊗[(Localization.Away c)] Ω[(Localization.Away (g₁ * a))⁄R] →+ ((Localization.Away (g₁ * a)) ⧸ J.map (algebraMap A (Localization.Away (g₁ * a)))) ⊗[(Localization.Away (g₁ * a))] Ω[(Localization.Away (g₁ * a))⁄R] :=
      TensorProduct.liftAddHom j0 (fun r' x ω => by
        rw [hj0, hj0]
        obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
        have e1 : r' • Ideal.Quotient.mk (Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) x0 =
            Ideal.Quotient.mk _ (r' * x0) := rfl
        rw [e1, hσmk, hσmk, map_mul, ← algebraMap_smul (A := (Localization.Away (g₁ * a))) r' ω, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        rfl)
    have hjt : ∀ (x : ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z')))) (ω : Ω[(Localization.Away (g₁ * a))⁄R]), j (x ⊗ₜ ω) = σ x ⊗ₜ ω := fun x ω => by
      change j0 x ω = _; rw [hj0]
    letI instMQ : Module ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) (((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) ⊗[(Localization.Away c)] Ω[(Localization.Away (g₁ * a))⁄R]) := TensorProduct.leftModule
    have hj : ∀ (r' : ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z')))) (m : ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z'))) ⊗[(Localization.Away c)] Ω[(Localization.Away (g₁ * a))⁄R]), j (r' • m) = σ r' • j m := by
      intro r' m
      induction m using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | tmul x ω =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, hjt, hjt, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
      | add m₁ m₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
    refine linearIndependent_of_semilinear σ hσ j hj _ ?_
    have : (j ∘ fun j' : Fin n => (1 : ((Localization.Away c) ⧸ Ideal.span (insert (algebraMap R (Localization.Away c) π) (Set.range z')))) ⊗ₜ[(Localization.Away c)] D R (Localization.Away (g₁ * a)) (algebraMap (Localization.Away c) (Localization.Away (g₁ * a)) (z' j'))) =
        fun j' : Fin n => (1 : (Localization.Away (g₁ * a)) ⧸ J.map (algebraMap A (Localization.Away (g₁ * a)))) ⊗ₜ[(Localization.Away (g₁ * a))] D R (Localization.Away (g₁ * a)) (algebraMap A (Localization.Away (g₁ * a)) (zb j')) := by
      funext j'
      simp only [Function.comp_apply]
      rw [hjt, map_one, hz'S]
    rw [this]
    exact hlin0
  refine ⟨g₁ * a, fun h => (Ideal.IsPrime.mem_or_mem ‹𝔭.IsPrime› h).elim hg₁ ha, r, n, (Localization.Away c), inferInstance,
    inferInstance, iCSg, inferInstance, hCsm, hsurj, fun i => algebraMap C (Localization.Away c) (W (Sum.inl i)), z', b',
    fun i => hb' (Sum.inl i), fun j => hb' (Sum.inr j), hJC', hlin⟩

end AnthropicSmoothChartData

