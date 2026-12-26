/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
import PaperLib.NumberTheory.ClassFieldHecke.PotentialGoodCM
import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.NumberTheory.LocalField.Unramified.Reduction

/-!
# Reduction of prime-to-`p` isogenies with point compatibility (port of PaperLib VeluReduction)

Port of `PaperLib.NumberTheory.ClassFieldHecke.VeluReduction` (formal-papers a83cc06f,
Apache-2.0, © The PaperLib contributors), generalised from endomorphisms to isogenies `W → W'`
between two curves with good reduction, and with the point compatibility of the reduced isogeny
made public. Used for CM-4e(ii) of the plan for `CMMainTheorem`.
-/


set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.VeluPointMap

namespace VasiuICM.PaperLibVelu

private lemma map_quadratic_eq {F E : Type*} [Field F] [Field E] (σ : F →+* E)
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] (φ : Hom W W) (b c : ℤ) :
    (φ ^ 2 - b • φ + c • 1).map σ = (φ.map σ) ^ 2 - b • (φ.map σ) + c • 1 := by
  simp only [sq, Hom.mul_def, Hom.map_add, Hom.map_sub, Hom.comp_map,
    Hom.map_zsmul, Hom.one_def, Hom.id_map]

private lemma map_variableChangeIsogeny {F E : Type*} [Field F] [Field E] (σ : F →+* E)
    {W₁ W₂ : WeierstrassCurve.Affine F} (C : VariableChange F) (h : C • W₁ = W₂)
    (h' : C.map σ • W₁.map σ = W₂.map σ) :
    (Isogeny.variableChangeIsogeny C h).map σ = Isogeny.variableChangeIsogeny (C.map σ) h' := by
  have hinv : (C.map σ)⁻¹ = C⁻¹.map σ := (map_inv (VariableChange.mapHom σ) C).symm
  have hu : ((C.map σ)⁻¹.u : E) = σ (C⁻¹.u : F) := by rw [hinv]; rfl
  have hr : (C.map σ)⁻¹.r = σ C⁻¹.r := by rw [hinv]; rfl
  have hs : (C.map σ)⁻¹.s = σ C⁻¹.s := by rw [hinv]; rfl
  have ht : (C.map σ)⁻¹.t = σ C⁻¹.t := by rw [hinv]; rfl
  refine Isogeny.ext (WeierstrassCurve.Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_of_X,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X,
      map_add, map_mul, map_pow,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X,
      ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap, hu, hr]
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_root,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root,
      map_add, map_mul, map_pow,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X,
      WeierstrassCurve.Affine.CoordinateRing.map_root,
      ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap, hu, hs, ht]

private lemma fieldPullback_map_veluX_veluY
    {F E : Type*} [Field F] [Field E] [DecidableEq F] [DecidableEq E] (σ : F →+* E)
    (W V : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (ψ : Isogeny W V)
    (hX : ψ.fieldPullback V.genericX = W.veluX Φ)
    (hY : ψ.fieldPullback V.genericY = W.veluY Φ) :
    let Φ' := Φ.map (mapAlongSelfHom W σ)
    have _ : Finite Φ' := Set.Finite.to_subtype
      ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image _)
    (ψ.map σ).fieldPullback (V.map σ).genericX = (W.map σ).veluX Φ' ∧
    (ψ.map σ).fieldPullback (V.map σ).genericY = (W.map σ).veluY Φ' := by
  intro Φ' _
  have h1 := functionField_map_veluX_veluY W Φ σ
  exact ⟨by rw [← WeierstrassCurve.Affine.FunctionField.map_genericX V σ,
      Isogeny.map_fieldPullback_map, hX]; exact h1.1,
    by rw [← WeierstrassCurve.Affine.FunctionField.map_genericY V σ,
      Isogeny.map_fieldPullback_map, hY]; exact h1.2⟩

private lemma exists_unramified_residueField_equiv.{u}
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (k₁ : Type u) [Field k₁] [Algebra 𝓀[L] k₁] [Module.Finite 𝓀[L] k₁] :
    ∃ (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L']),
      Nonempty (𝓀[L'] ≃ₐ[𝓀[L]] k₁) := by
  classical
  let f₁ := Module.finrank 𝓀[L] k₁
  let L' := TauCeti.unramifiedExtension L (AlgebraicClosure L) f₁
  let _ := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) L'
  let _ := finiteIntermediateFieldTopology L (AlgebraicClosure L) L'
  have _ := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) L'
  have _ := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) L'
  have _ : IsUnramified L L' := isUnramified_unramifiedExtension
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.nonempty_residueFieldAlgEquiv_unramifiedExtension L (AlgebraicClosure L) k₁⟩

private lemma exists_divisionField_localField.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {ℓ : ℕ} [NeZero ℓ] (hℓk : (ℓ : 𝓀[K]) ≠ 0) (hℓK : (ℓ : K) ≠ 0) :
    ∃ (M : Type u) (_ : Field M) (_ : ValuativeRel M) (_ : TopologicalSpace M)
      (_ : IsNonarchimedeanLocalField M) (_ : Algebra K M) (_ : ValuativeExtension K M)
      (_ : IsUnramified K M) (_ : DecidableEq M) (_ : DecidableEq 𝓀[M])
      (_ : (W⁄M).IsElliptic),
      Nat.card (AddSubgroup.torsionBy (W⁄M).toAffine.Point ℓ) = ℓ ^ 2 := by
  classical
  let M := W.divisionField ℓ
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
  have _ := finiteIntermediateField_valuativeExtension K (SeparableClosure K) M
  have _ : IsUnramified K M := isUnramified_divisionField_of_goodReduction W hℓk
  have hWM_ell : (W⁄M).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hWM_ell, WeierstrassCurve.natCard_torsionBy_of_divisionField_le hℓK (le_refl M)⟩

/-- At good reduction, the reduction map is injective on prime-to-`p` `n`-torsion points. -/
private theorem reductionHom_inj_on_torsion
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0) {P₁ P₂ : W.toAffine.Point}
    (h1 : n • P₁ = 0) (h2 : n • P₂ = 0)
    (heq : WeierstrassCurve.Affine.Point.reductionHom (valuation K) P₁ =
      WeierstrassCurve.Affine.Point.reductionHom (valuation K) P₂) :
    P₁ = P₂ := by
  let eTor := W.toAffine.torsionNonsingularReductionAddEquivOfLocalField hn
  have hmem₁ : P₁ ∈ W.toAffine.nonsingularReduction (valuation K) := by simp
  have hmem₂ : P₂ ∈ W.toAffine.nonsingularReduction (valuation K) := by simp
  let x₁ : Submodule.torsionBy ℤ (W.toAffine.nonsingularReduction (valuation K)) (n : ℤ) :=
    ⟨⟨P₁, hmem₁⟩, by
      change (n : ℤ) • (⟨P₁, hmem₁⟩ : W.toAffine.nonsingularReduction (valuation K)) = 0
      apply Subtype.ext
      simpa using h1⟩
  let x₂ : Submodule.torsionBy ℤ (W.toAffine.nonsingularReduction (valuation K)) (n : ℤ) :=
    ⟨⟨P₂, hmem₂⟩, by
      change (n : ℤ) • (⟨P₂, hmem₂⟩ : W.toAffine.nonsingularReduction (valuation K)) = 0
      apply Subtype.ext
      simpa using h2⟩
  have hx : eTor x₁ = eTor x₂ := by
    apply Subtype.ext
    dsimp only [eTor]
    rw [WeierstrassCurve.Affine.coe_torsionNonsingularReductionAddEquivOfLocalField_apply,
      WeierstrassCurve.Affine.coe_torsionNonsingularReductionAddEquivOfLocalField_apply]
    change W.toAffine.nonsingularReductionHom (valuation K) ⟨P₁, hmem₁⟩ =
      W.toAffine.nonsingularReductionHom (valuation K) ⟨P₂, hmem₂⟩
    rw [← WeierstrassCurve.Affine.Point.reductionHom_apply (valuation K) P₁ hmem₁,
      ← WeierstrassCurve.Affine.Point.reductionHom_apply (valuation K) P₂ hmem₂]
    exact heq
  exact congrArg (fun z ↦ z.val.val) (eTor.injective hx)

/-- Stage 1: Over the unramified `N`-division field `L / K` (`N = c.natAbs`), a prime-to-`p`
quadratic endomorphism `φ` factors as `variableChangeIsogeny D ∘ veluIsogeny Φ` with `Φ` an
`N`-torsion subgroup of `(W⁄L)(L)`. -/
private theorem exists_velu_over_unramified.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) (hNk : (c.natAbs : 𝓀[K]) ≠ 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L)
      (_ : IsUnramified K L) (_ : DecidableEq L) (_ : DecidableEq 𝓀[L])
      (_ : (W⁄L).IsElliptic) (_ : IsMinimal 𝒪[L] (W⁄L))
      (_ : (integralModel 𝒪[L] (W⁄L)).IsElliptic)
      (ψL : Isogeny (W⁄L).toAffine (W⁄L).toAffine)
      (D : VariableChange L)
      (hD : D • WeierstrassCurve.Affine.veluCurve (W⁄L).toAffine ψL.ker = (W⁄L).toAffine),
      φ.map (algebraMap K L) = Hom.ofIsogeny ψL ∧
      (Isogeny.variableChangeIsogeny D hD).comp
        (WeierstrassCurve.Affine.veluIsogeny (W⁄L).toAffine ψL.ker) = ψL ∧
      (∀ R : ψL.ker, c.natAbs • R.val = 0) := by
  classical
  set N : ℕ := c.natAbs
  have ⟨hdeg, hφ_ne⟩ := degree_eq_of_quadratic hdisc φ hφ
  have hN_pos : 0 < N := by
    have : 0 < c := by nlinarith [sq_nonneg b]
    omega
  have _ : NeZero N := ⟨hN_pos.ne'⟩
  have hNK : (N : K) ≠ 0 := fun h0 ↦ hNk <| by
    have hO : (N : 𝒪[K]) = 0 := FaithfulSMul.algebraMap_injective 𝒪[K] K (by simpa using h0)
    simpa using congrArg (residue 𝒪[K]) hO
  let L := W.divisionField N
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have _ := finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  have _ : IsUnramified K L := isUnramified_divisionField_of_goodReduction W hNk
  have hWL_ell : (W⁄L).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hWL_min : IsMinimal 𝒪[L] (W⁄L) := isMinimal_baseChange_of_isUnramified W
  have hW_good : W.HasGoodReduction 𝒪[K] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K] W).2
      ‹(integralModel 𝒪[K] W).IsElliptic›.isUnit
  have hWL_good : (W⁄L).HasGoodReduction 𝒪[L] :=
    (hasGoodReduction_baseChange_iff 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing W).2
      hW_good
  have hWL_intEll : (integralModel 𝒪[L] (W⁄L)).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] (W⁄L)).1 hWL_good⟩
  let φL : Hom (W⁄L).toAffine (W⁄L).toAffine := φ.map (algebraMap K L)
  have hφL_ne : φL ≠ 0 := fun h ↦ hφ_ne ((Hom.map_eq_zero_iff φ (algebraMap K L)).1 h)
  obtain ⟨ψL, hψL_eq⟩ := (Hom.eq_zero_or_exists_ofIsogeny φL).resolve_left hφL_ne
  have hψL_deg : ψL.degree = N := by
    rw [← Hom.degree_ofIsogeny, ← hψL_eq]
    exact (Hom.degree_map _ _).trans hdeg
  have hNL_field : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]; exact (map_ne_zero _).2 hNK
  have _ : Algebra.IsSeparable ψL.fieldPullback.fieldRange (W⁄L).toAffine.FunctionField :=
    isSeparable_of_degree_ne_zero ψL (by rwa [hψL_deg])
  let ψs := ψL.map (algebraMap L (SeparableClosure K))
  have hψs_deg : ψs.degree = N := (Isogeny.degree_map _ _).trans hψL_deg
  have hNs : (N : SeparableClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (SeparableClosure K))]
    exact (map_ne_zero _).2 hNK
  have _ : Algebra.IsSeparable ψs.fieldPullback.fieldRange
      ((W⁄L).toAffine.map (algebraMap L (SeparableClosure K))).FunctionField :=
    isSeparable_of_degree_ne_zero ψs (by rwa [hψs_deg])
  have hψs_tor : ∀ P : ψs.ker, N • P.val = 0 := fun ⟨P, hP⟩ ↦ by
    let Qs := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm P
    have hQs_ker : (Hom.ofIsogeny ψs).pointMap Qs = 0 := by
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero]
      simpa [Qs] using hP
    have hdual : (Hom.ofIsogeny ψs).dual.comp (Hom.ofIsogeny ψs) = N • Hom.id _ := by
      rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hψs_deg]
    have hpt := congrArg (fun f : Hom _ _ ↦ f.pointMap Qs) hdual
    simp only [Hom.comp_pointMap, hQs_ker, Hom.pointMap_zero, Hom.nsmul_pointMap,
      Hom.id_pointMap] at hpt
    have := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
      ((W⁄L).toAffine.map (algebraMap L (SeparableClosure K)))) hpt.symm
    simpa [Qs] using this
  let fker : ψL.ker → ψs.ker := fun P ↦
    ⟨mapAlongSelfHom (W⁄L).toAffine (algebraMap L (SeparableClosure K)) P.val,
      (mem_ker_map_iff ψL (algebraMap L (SeparableClosure K))
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W⁄L).toAffine).symm P.val)).mp
        (by simp)⟩
  have hψL_ker_card : Nat.card ψL.ker = ψL.degree := by
    have hcard_s : Nat.card ψs.ker = N := by rw [ψs.card_ker_eq_degree, hψs_deg]
    have hsurj : Function.Surjective fker := by
      intro ⟨P, hP⟩
      let Qs := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm P
      have hNQs : N • Qs = 0 := by
        have h1 := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm
          (hψs_tor ⟨P, hP⟩)
        simpa [Qs] using h1
      have hbc : (W⁄L).map (algebraMap L (SeparableClosure K)) = W⁄(SeparableClosure K) := by
        rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
        rfl
      let ebc := AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) ↦
        V.toAffine.Point) hbc
      have hmem : ebc Qs ∈ AddSubgroup.torsionBy (W⁄(SeparableClosure K)).toAffine.Point N := by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hNQs, map_zero]
      obtain ⟨QL, hQL⟩ :=
        (W.divisionField_le_iff_forall_exists_map_eq (L := L)).1 le_rfl (ebc Qs) hmem
      have hQL_map : QL.mapAlong (algebraMap L (SeparableClosure K))
          (algebraMap L (SeparableClosure K)).injective = Qs := by
        apply ebc.injective
        rw [← hQL, WeierstrassCurve.Affine.Point.map_eq_cast_mapAlong L.val QL]
        rfl
      refine ⟨⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          (W⁄L).toAffine QL, ?_⟩, ?_⟩
      · rw [mem_ker_map_iff ψL (algebraMap L (SeparableClosure K)) QL, hQL_map]
        simpa [Qs] using hP
      · apply Subtype.ext
        simp only [fker, mapAlongSelfHom_apply, AddEquiv.symm_apply_apply, hQL_map]
        exact AddEquiv.apply_symm_apply _ P
    have hinj : Function.Injective fker := fun P₁ P₂ h ↦
      Subtype.ext (mapAlongSelfHom_injective _ _ (congrArg Subtype.val h))
    rw [Nat.card_congr (Equiv.ofBijective fker ⟨hinj, hsurj⟩), hcard_s, hψL_deg]
  obtain ⟨D, ⟨hD, hfac⟩, -⟩ :=
    WeierstrassCurve.Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq
      ψL hψL_ker_card
  have hΦ_tor : ∀ R : ψL.ker, N • R.val = 0 := fun R ↦ by
    apply mapAlongSelfHom_injective (W⁄L).toAffine (algebraMap L (SeparableClosure K))
    rw [map_nsmul, map_zero]
    exact hψs_tor (fker R)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL_ell, hWL_min, hWL_intEll,
    ψL, D, hD, hψL_eq, hfac, hΦ_tor⟩

/-- Generalisation of stage 1 to an isogeny `ψ : W → W'` of degree `N` prime to `p`. -/
theorem exists_velu_over_unramified_isogeny.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    [IsMinimal 𝒪[K] W'] [(integralModel 𝒪[K] W').IsElliptic]
    {N : ℕ} (hNk : (N : 𝓀[K]) ≠ 0)
    (ψ : Isogeny W.toAffine W'.toAffine) (hdeg : ψ.degree = N) :
    ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L)
      (_ : IsUnramified K L) (_ : DecidableEq L) (_ : DecidableEq 𝓀[L])
      (_ : (W⁄L).IsElliptic) (_ : IsMinimal 𝒪[L] (W⁄L))
      (_ : (integralModel 𝒪[L] (W⁄L)).IsElliptic)
      (_ : (W'⁄L).IsElliptic) (_ : IsMinimal 𝒪[L] (W'⁄L))
      (_ : (integralModel 𝒪[L] (W'⁄L)).IsElliptic)
      (ψL : Isogeny (W⁄L).toAffine (W'⁄L).toAffine)
      (D : VariableChange L)
      (hD : D • WeierstrassCurve.Affine.veluCurve (W⁄L).toAffine ψL.ker = (W'⁄L).toAffine),
      ψ.map (algebraMap K L) = ψL ∧
      (Isogeny.variableChangeIsogeny D hD).comp
        (WeierstrassCurve.Affine.veluIsogeny (W⁄L).toAffine ψL.ker) = ψL ∧
      (∀ R : ψL.ker, N • R.val = 0) := by
  classical
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h ↦ hNk (by simp [h])
  have _ : NeZero N := ⟨hN_pos.ne'⟩
  have hNK : (N : K) ≠ 0 := fun h0 ↦ hNk <| by
    have hO : (N : 𝒪[K]) = 0 := FaithfulSMul.algebraMap_injective 𝒪[K] K (by simpa using h0)
    simpa using congrArg (residue 𝒪[K]) hO
  let L := W.divisionField N
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have _ := finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  have _ : IsUnramified K L := isUnramified_divisionField_of_goodReduction W hNk
  have hWL_ell : (W⁄L).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hWL_min : IsMinimal 𝒪[L] (W⁄L) := isMinimal_baseChange_of_isUnramified W
  have hW_good : W.HasGoodReduction 𝒪[K] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K] W).2
      ‹(integralModel 𝒪[K] W).IsElliptic›.isUnit
  have hWL_good : (W⁄L).HasGoodReduction 𝒪[L] :=
    (hasGoodReduction_baseChange_iff 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing W).2
      hW_good
  have hWL_intEll : (integralModel 𝒪[L] (W⁄L)).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] (W⁄L)).1 hWL_good⟩
  have hW'L_ell : (W'⁄L).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hW'L_min : IsMinimal 𝒪[L] (W'⁄L) := isMinimal_baseChange_of_isUnramified W'
  have hW'_good : W'.HasGoodReduction 𝒪[K] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K] W').2
      ‹(integralModel 𝒪[K] W').IsElliptic›.isUnit
  have hW'L_good : (W'⁄L).HasGoodReduction 𝒪[L] :=
    (hasGoodReduction_baseChange_iff 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing W').2
      hW'_good
  have hW'L_intEll : (integralModel 𝒪[L] (W'⁄L)).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] (W'⁄L)).1 hW'L_good⟩
  let ψL : Isogeny (W⁄L).toAffine (W'⁄L).toAffine := ψ.map (algebraMap K L)
  have hψL_eq : ψ.map (algebraMap K L) = ψL := rfl
  have hψL_deg : ψL.degree = N := (Isogeny.degree_map _ _).trans hdeg
  have hNL_field : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]; exact (map_ne_zero _).2 hNK
  have _ : Algebra.IsSeparable ψL.fieldPullback.fieldRange (W⁄L).toAffine.FunctionField :=
    isSeparable_of_degree_ne_zero ψL (by rwa [hψL_deg])
  let ψs := ψL.map (algebraMap L (SeparableClosure K))
  have hψs_deg : ψs.degree = N := (Isogeny.degree_map _ _).trans hψL_deg
  have hNs : (N : SeparableClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (SeparableClosure K))]
    exact (map_ne_zero _).2 hNK
  have _ : Algebra.IsSeparable ψs.fieldPullback.fieldRange
      ((W⁄L).toAffine.map (algebraMap L (SeparableClosure K))).FunctionField :=
    isSeparable_of_degree_ne_zero ψs (by rwa [hψs_deg])
  have hψs_tor : ∀ P : ψs.ker, N • P.val = 0 := fun ⟨P, hP⟩ ↦ by
    let Qs := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm P
    have hQs_ker : (Hom.ofIsogeny ψs).pointMap Qs = 0 := by
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero]
      simpa [Qs] using hP
    have hdual : (Hom.ofIsogeny ψs).dual.comp (Hom.ofIsogeny ψs) = N • Hom.id _ := by
      rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hψs_deg]
    have hpt := congrArg (fun f : Hom _ _ ↦ f.pointMap Qs) hdual
    simp only [Hom.comp_pointMap, hQs_ker, Hom.pointMap_zero, Hom.nsmul_pointMap,
      Hom.id_pointMap] at hpt
    have := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
      ((W⁄L).toAffine.map (algebraMap L (SeparableClosure K)))) hpt.symm
    simpa [Qs] using this
  let fker : ψL.ker → ψs.ker := fun P ↦
    ⟨mapAlongSelfHom (W⁄L).toAffine (algebraMap L (SeparableClosure K)) P.val,
      (mem_ker_map_iff ψL (algebraMap L (SeparableClosure K))
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W⁄L).toAffine).symm P.val)).mp
        (by simp)⟩
  have hψL_ker_card : Nat.card ψL.ker = ψL.degree := by
    have hcard_s : Nat.card ψs.ker = N := by rw [ψs.card_ker_eq_degree, hψs_deg]
    have hsurj : Function.Surjective fker := by
      intro ⟨P, hP⟩
      let Qs := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm P
      have hNQs : N • Qs = 0 := by
        have h1 := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm
          (hψs_tor ⟨P, hP⟩)
        simpa [Qs] using h1
      have hbc : (W⁄L).map (algebraMap L (SeparableClosure K)) = W⁄(SeparableClosure K) := by
        rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
        rfl
      let ebc := AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) ↦
        V.toAffine.Point) hbc
      have hmem : ebc Qs ∈ AddSubgroup.torsionBy (W⁄(SeparableClosure K)).toAffine.Point N := by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hNQs, map_zero]
      obtain ⟨QL, hQL⟩ :=
        (W.divisionField_le_iff_forall_exists_map_eq (L := L)).1 le_rfl (ebc Qs) hmem
      have hQL_map : QL.mapAlong (algebraMap L (SeparableClosure K))
          (algebraMap L (SeparableClosure K)).injective = Qs := by
        apply ebc.injective
        rw [← hQL, WeierstrassCurve.Affine.Point.map_eq_cast_mapAlong L.val QL]
        rfl
      refine ⟨⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          (W⁄L).toAffine QL, ?_⟩, ?_⟩
      · rw [mem_ker_map_iff ψL (algebraMap L (SeparableClosure K)) QL, hQL_map]
        simpa [Qs] using hP
      · apply Subtype.ext
        simp only [fker, mapAlongSelfHom_apply, AddEquiv.symm_apply_apply, hQL_map]
        exact AddEquiv.apply_symm_apply _ P
    have hinj : Function.Injective fker := fun P₁ P₂ h ↦
      Subtype.ext (mapAlongSelfHom_injective _ _ (congrArg Subtype.val h))
    rw [Nat.card_congr (Equiv.ofBijective fker ⟨hinj, hsurj⟩), hcard_s, hψL_deg]
  obtain ⟨D, ⟨hD, hfac⟩, -⟩ :=
    WeierstrassCurve.Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq
      ψL hψL_ker_card
  have hΦ_tor : ∀ R : ψL.ker, N • R.val = 0 := fun R ↦ by
    apply mapAlongSelfHom_injective (W⁄L).toAffine (algebraMap L (SeparableClosure K))
    rw [map_nsmul, map_zero]
    exact hψs_tor (fker R)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL_ell, hWL_min, hWL_intEll,
    hW'L_ell, hW'L_min, hW'L_intEll, ψL, D, hD, hψL_eq, hfac, hΦ_tor⟩

private lemma exists_velu_ker_equiv_baseChange
    {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [DecidableEq L] [DecidableEq 𝓀[L]] [Algebra K L] [ValuativeExtension K L]
    (W : WeierstrassCurve K) [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    [IsMinimal 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
    (hred : (W⁄L).reduction 𝒪[L] = (W.reduction 𝒪[K])⁄𝓀[L])
    (Φ : AddSubgroup (W.toAffine⁄K).toAffine.Point)
    (Φ_res : AddSubgroup ((W.reduction 𝒪[K]).toAffine⁄𝓀[K]).toAffine.Point)
    (eΦ : Φ ≃ Φ_res)
    (heΦ : ∀ R : Φ,
      WeierstrassCurve.Affine.Point.reductionHom (valuation K)
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.reduction 𝒪[K]).toAffine).symm (eΦ R).val) :
    ∃ (eΦL : ↥(Φ.map (mapAlongSelfHom W.toAffine (algebraMap K L))) ≃
        ↥(Φ_res.map
          (mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L])))),
      ∀ R,
        AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hred
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W⁄L).toAffine).symm R.val)) =
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((W.reduction 𝒪[K])⁄𝓀[L]).toAffine).symm (eΦL R).val := by
  let f1 : Φ → Φ.map (mapAlongSelfHom W.toAffine (algebraMap K L)) :=
    fun R ↦ ⟨mapAlongSelfHom W.toAffine (algebraMap K L) R.val, ⟨R.val, R.property, rfl⟩⟩
  have hf1_bij : Function.Bijective f1 :=
    ⟨fun R₁ R₂ h ↦ Subtype.ext (mapAlongSelfHom_injective _ _ (congrArg Subtype.val h)),
     by rintro ⟨_, R, hR, rfl⟩; exact ⟨⟨R, hR⟩, rfl⟩⟩
  let e1 := Equiv.ofBijective f1 hf1_bij
  let f2 : Φ_res → Φ_res.map
      (mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L])) :=
    fun R ↦ ⟨mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L]) R.val,
      ⟨R.val, R.property, rfl⟩⟩
  have hf2_bij : Function.Bijective f2 :=
    ⟨fun R₁ R₂ h ↦ Subtype.ext (mapAlongSelfHom_injective _ _ (congrArg Subtype.val h)),
     by rintro ⟨_, R, hR, rfl⟩; exact ⟨⟨R, hR⟩, rfl⟩⟩
  let e2 := Equiv.ofBijective f2 hf2_bij
  refine ⟨(e1.symm.trans eΦ).trans e2, fun R ↦ ?_⟩
  obtain ⟨R₀, rfl⟩ := e1.surjective R
  have hL : (WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W⁄L).toAffine).symm (e1 R₀).val =
      ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R₀.val).mapAlong
        (algebraMap K L) (algebraMap K L).injective := by
    change (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.toAffine.map (algebraMap K L))).symm
        (mapAlongSelfHom W.toAffine (algebraMap K L) R₀.val) = _
    rw [mapAlongSelfHom_apply, AddEquiv.symm_apply_apply]
  have hR : (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        ((W.reduction 𝒪[K])⁄𝓀[L]).toAffine).symm
          (((e1.symm.trans eΦ).trans e2) (e1 R₀)).val =
      ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.reduction 𝒪[K]).toAffine).symm (eΦ R₀).val).mapAlong
        (algebraMap 𝓀[K] 𝓀[L]) (algebraMap 𝓀[K] 𝓀[L]).injective := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        ((W.reduction 𝒪[K]).toAffine.map (algebraMap 𝓀[K] 𝓀[L]))).symm
        (mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L])
          (eΦ R₀).val) = _
    rw [mapAlongSelfHom_apply, AddEquiv.symm_apply_apply]
  rw [hL, hR, reductionHom_mapAlong_eq W hred, heΦ R₀]; rfl

private lemma equation_xCoord_yCoord_of_ne_zero {F : Type*} [Field F]
    {W : WeierstrassCurve.Affine F} {P : W.Point} (hP : P ≠ 0) :
    W.Equation P.xCoord P.yCoord := by
  rcases P with _ | ⟨a, b, hab⟩
  · exact (hP rfl).elim
  · simpa [WeierstrassCurve.Affine.Point.xCoord_some,
      WeierstrassCurve.Affine.Point.yCoord_some] using hab.1

private lemma exists_unramified_five_points_lifting.{u}
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq 𝓀[L]]
    (W : WeierstrassCurve L) [W.IsElliptic]
    [IsMinimal 𝒪[L] W] [(integralModel 𝒪[L] W).IsElliptic]
    [(W.reduction 𝒪[L]).IsElliptic]
    (Φ_res : AddSubgroup ((W.reduction 𝒪[L]).toAffine⁄𝓀[L]).toAffine.Point)
    [Finite Φ_res] :
    ∃ (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : (W⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (W⁄L'))
      (_ : (integralModel 𝒪[L'] (W⁄L')).IsElliptic)
      (Q_res : Fin 5 → ((W.reduction 𝒪[L])⁄𝓀[L']).toAffine.Point)
      (Q_lift : Fin 5 → (W⁄L').toAffine.Point),
      let V_res : WeierstrassCurve 𝓀[L] :=
        WeierstrassCurve.Affine.veluCurve (W.reduction 𝒪[L]).toAffine Φ_res
      let ψ_Vres :
          Isogeny ((W.reduction 𝒪[L])⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
        (WeierstrassCurve.Affine.veluIsogeny (W.reduction 𝒪[L]).toAffine Φ_res).map
          (algebraMap 𝓀[L] 𝓀[L'])
      let R_res : Fin 5 → (V_res⁄𝓀[L']).toAffine.Point :=
        fun i ↦ (Hom.ofIsogeny ψ_Vres).pointMap (Q_res i)
      (∀ i, AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point)
        (W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing)
        (WeierstrassCurve.Affine.Point.reductionHom (valuation L') (Q_lift i)) = Q_res i) ∧
      (∀ i, R_res i ≠ 0) ∧
      (Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).det ≠ 0 := by
  let Wres : WeierstrassCurve 𝓀[L] := W.reduction 𝒪[L]
  let V_res : WeierstrassCurve 𝓀[L] := WeierstrassCurve.Affine.veluCurve Wres.toAffine Φ_res
  have hVres_ell : V_res.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve Wres.toAffine Φ_res
  let kbar := AlgebraicClosure 𝓀[L]
  let _ : DecidableEq kbar := Classical.decEq kbar
  let Vres_bar := V_res⁄kbar
  have hVres_bar_ell : Vres_bar.IsElliptic := by
    dsimp only [Vres_bar, WeierstrassCurve.baseChange]; infer_instance
  obtain ⟨R_bar, hR_bar_ne, hM_bar_det⟩ := exists_five_points_det_ne_zero Vres_bar
  let ψ_res_bar : Hom (Wres⁄kbar).toAffine Vres_bar.toAffine :=
    (Hom.ofIsogeny (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res)).map
      (algebraMap 𝓀[L] kbar)
  have hψ_res_bar_ne : ψ_res_bar ≠ 0 := fun h ↦
    Hom.ofIsogeny_ne_zero _ ((Hom.map_eq_zero_iff _ _).1 h)
  have hQ_bar_exists : ∀ i : Fin 5, ∃ Q : (Wres⁄kbar).toAffine.Point,
      ψ_res_bar.pointMap Q = R_bar i := fun i ↦
    Hom.pointMap_surjective hψ_res_bar_ne (R_bar i)
  choose Q_bar hQ_bar using hQ_bar_exists
  let coords : Finset kbar :=
    Finset.univ.image (fun i : Fin 5 ↦ (Q_bar i).xCoord) ∪
      Finset.univ.image (fun i : Fin 5 ↦ (Q_bar i).yCoord)
  let k₁ : IntermediateField 𝓀[L] kbar := IntermediateField.adjoin 𝓀[L] (coords : Set kbar)
  have _ : Module.Finite 𝓀[L] k₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  obtain ⟨L', _, _, _, _, _, _, _, _, _, ⟨ek⟩⟩ :=
    exists_unramified_residueField_equiv (L := L) k₁
  have hWL'_ell : (W⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hWL'_min : IsMinimal 𝒪[L'] (W⁄L') := isMinimal_baseChange_of_isUnramified W
  have hW_good : W.HasGoodReduction 𝒪[L] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] W).2
      ‹(integralModel 𝒪[L] W).IsElliptic›.isUnit
  have hWL'_good : (W⁄L').HasGoodReduction 𝒪[L'] :=
    (hasGoodReduction_baseChange_iff 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing W).2
      hW_good
  have hWL'_intEll : (integralModel 𝒪[L'] (W⁄L')).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L'] (W⁄L')).1 hWL'_good⟩
  have hWL'_red : (W⁄L').reduction 𝒪[L'] = Wres⁄𝓀[L'] :=
    W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing
  let ιk : 𝓀[L'] →ₐ[𝓀[L]] kbar := k₁.val.comp ek.toAlgHom
  have hιk_comp : ιk.toRingHom.comp (algebraMap 𝓀[L] 𝓀[L']) = algebraMap 𝓀[L] kbar := by
    ext z; exact ιk.commutes z
  have hQ_res_exists : ∀ i : Fin 5, ∃ Q : (Wres⁄𝓀[L']).toAffine.Point,
      WeierstrassCurve.Affine.Point.map ιk Q = Q_bar i := fun i ↦ by
    rcases hQi : Q_bar i with _ | ⟨x, y, hxy⟩
    · exact ⟨0, by simp [← WeierstrassCurve.Affine.Point.zero_def]⟩
    · have hxmem : x ∈ k₁ := IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨i, Finset.mem_univ i, by rw [hQi, WeierstrassCurve.Affine.Point.xCoord_some]⟩)))
      have hymem : y ∈ k₁ := IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨i, Finset.mem_univ i, by rw [hQi, WeierstrassCurve.Affine.Point.yCoord_some]⟩)))
      let x' : 𝓀[L'] := ek.symm ⟨x, hxmem⟩
      let y' : 𝓀[L'] := ek.symm ⟨y, hymem⟩
      have hx' : ιk x' = x := by simp [ιk, x']
      have hy' : ιk y' = y := by simp [ιk, y']
      have hxy' : (Wres⁄𝓀[L']).toAffine.Nonsingular x' y' := by
        rw [← WeierstrassCurve.Affine.map_nonsingular _ ιk.toRingHom.injective x' y']
        have hbc : (Wres⁄𝓀[L']).toAffine.map ιk.toRingHom = (Wres⁄kbar).toAffine :=
          congrArg WeierstrassCurve.toAffine <| by
            rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
              WeierstrassCurve.map_map, hιk_comp]
        rw [hbc]
        simpa [hx', hy'] using hxy
      refine ⟨.some x' y' hxy', ?_⟩
      simp only [WeierstrassCurve.Affine.Point.map_some, hx', hy']
  choose Q_res hQ_res using hQ_res_exists
  let eWres : ((W⁄L').reduction 𝒪[L']).toAffine.Point ≃+ (Wres⁄𝓀[L']).toAffine.Point :=
    AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point) hWL'_red
  have hQ_lift_exists : ∀ i : Fin 5, ∃ Q : (W⁄L').toAffine.Point,
      eWres (WeierstrassCurve.Affine.Point.reductionHom (valuation L') Q) = Q_res i := fun i ↦ by
    obtain ⟨Q, hQ⟩ := WeierstrassCurve.Affine.Point.reductionHom_surjective (valuation L')
      (W := (W⁄L').toAffine) (eWres.symm (Q_res i))
    exact ⟨Q, by rw [hQ, eWres.apply_symm_apply]⟩
  choose Q_lift hQ_lift using hQ_lift_exists
  let ψ_Vres : Isogeny (Wres⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res).map (algebraMap 𝓀[L] 𝓀[L'])
  let R_res : Fin 5 → (V_res⁄𝓀[L']).toAffine.Point := fun i ↦
    (Hom.ofIsogeny ψ_Vres).pointMap (Q_res i)
  have hR_res_map : ∀ i, WeierstrassCurve.Affine.Point.map ιk (R_res i) = R_bar i := fun i ↦ by
    have hpm := Hom.pointMap_map_algebraMap_map
      (Hom.ofIsogeny (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res)) ιk (Q_res i)
    have hψ : Hom.ofIsogeny ψ_Vres =
        (Hom.ofIsogeny (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res)).map
          (algebraMap 𝓀[L] 𝓀[L']) :=
      (Hom.ofIsogeny_map _ _).symm
    dsimp only [R_res]
    rw [hψ, ← hQ_bar i, ← hQ_res i]
    exact hpm.symm
  have hR_res_ne : ∀ i, R_res i ≠ 0 := fun i h0 ↦ hR_bar_ne i <| by
    rw [← hR_res_map i, h0, map_zero]
  have hM_res_det :
      (Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg ιk.toRingHom h0
    rw [map_zero, RingHom.map_det] at h1
    change ((Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).map
      ιk.toRingHom).det = 0 at h1
    have hmat : (Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).map ιk.toRingHom =
        Matrix.of fun i ↦ curveRow (R_bar i).xCoord (R_bar i).yCoord := by
      ext i j
      have hx : ιk (R_res i).xCoord = (R_bar i).xCoord := by
        rw [← hR_res_map i]; cases R_res i <;> simp
      have hy : ιk (R_res i).yCoord = (R_bar i).yCoord := by
        rw [← hR_res_map i]; cases R_res i <;> simp
      simp only [Matrix.map_apply, Matrix.of_apply, curveRow_map]
      change curveRow (ιk (R_res i).xCoord) (ιk (R_res i).yCoord) j = _
      rw [hx, hy]
    rw [hmat] at h1
    exact hM_bar_det h1
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL'_ell, hWL'_min, hWL'_intEll,
    Q_res, Q_lift, hQ_lift, hR_res_ne, hM_res_det⟩

/-- Stage 2: Given a good-reduction curve `W / L` and a prime-to-`p` finite `N`-torsion subgroup
`Φ` with Vélu quotient `V = veluCurve W Φ` and isomorphism `D • V = W`, construct an unramified
extension `L' / L` and an integral variable change `D_int : VariableChange 𝒪[L']` lifting `D`
whose reduction identifies `(veluCurve Wres Φ_res)⁄𝓀[L']` with
`(W.reduction 𝒪[L])⁄𝓀[L']`. -/
private theorem exists_reduced_velu_model.{u}
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
    (W : WeierstrassCurve L) [W.IsElliptic]
    [IsMinimal 𝒪[L] W] [(integralModel 𝒪[L] W).IsElliptic]
    [(W.reduction 𝒪[L]).IsElliptic]
    {N : ℕ} (hNL : (N : 𝓀[L]) ≠ 0)
    (Φ : AddSubgroup (W.toAffine⁄L).toAffine.Point) [Finite Φ]
    (hΦ_tor : ∀ R : Φ, N • R.val = 0)
    (D : VariableChange L)
    (hD : D • WeierstrassCurve.Affine.veluCurve W.toAffine Φ = W.toAffine) :
    ∃ (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : (W⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (W⁄L'))
      (_ : (integralModel 𝒪[L'] (W⁄L')).IsElliptic)
      (Φ_res : AddSubgroup ((W.reduction 𝒪[L]).toAffine⁄𝓀[L]).toAffine.Point)
      (_ : Finite Φ_res) (D_int : VariableChange 𝒪[L'])
      (eΦ' : ↥(Φ.map (mapAlongSelfHom W.toAffine (algebraMap L L'))) ≃
        ↥(Φ_res.map
          (mapAlongSelfHom (W.reduction 𝒪[L]).toAffine (algebraMap 𝓀[L] 𝓀[L'])))),
      (∀ R : Φ_res, N • R.val = 0) ∧
      D_int.baseChange L' = D.baseChange L' ∧
      (D_int.map (residue 𝒪[L'])) •
        ((WeierstrassCurve.Affine.veluCurve
          (W.reduction 𝒪[L]).toAffine Φ_res)⁄𝓀[L']).toAffine =
        ((W⁄L').reduction 𝒪[L']).toAffine ∧
      (∀ R,
        AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point)
          (W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing)
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L')
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
              (W⁄L').toAffine).symm R.val)) =
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((W.reduction 𝒪[L])⁄𝓀[L']).toAffine).symm (eΦ' R).val) := by
  let V : WeierstrassCurve L := WeierstrassCurve.Affine.veluCurve W.toAffine Φ
  have hV_ell : V.IsElliptic := WeierstrassCurve.Affine.isElliptic_veluCurve W.toAffine Φ
  let Wres : WeierstrassCurve 𝓀[L] := W.reduction 𝒪[L]
  let redL : W.toAffine.Point →+ Wres.toAffine.Point :=
    WeierstrassCurve.Affine.Point.reductionHom (valuation L)
  let redSelf : (W.toAffine⁄L).toAffine.Point →+ (Wres.toAffine⁄𝓀[L]).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).toAddMonoidHom.comp
      (redL.comp (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom)
  let Φ_res : AddSubgroup (Wres.toAffine⁄𝓀[L]).toAffine.Point := Φ.map redSelf
  have hΦ_res_fin : Finite Φ_res := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image redSelf)
  have hΦ_res_tor : ∀ R : Φ_res, N • R.val = 0 := by
    rintro ⟨_, R, hR, rfl⟩
    rw [← map_nsmul, hΦ_tor ⟨R, hR⟩, map_zero]
  let V_res : WeierstrassCurve 𝓀[L] := WeierstrassCurve.Affine.veluCurve Wres.toAffine Φ_res
  have hVres_ell : V_res.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve Wres.toAffine Φ_res
  obtain ⟨L', _, _, _, _, _, _, _, _, _, hWL'_ell, hWL'_min, hWL'_intEll,
      Q_res, Q_lift, hQ_lift, hR_res_ne, hM_res_det⟩ :=
    exists_unramified_five_points_lifting W Φ_res
  have hWL'_red : (W⁄L').reduction 𝒪[L'] = Wres⁄𝓀[L'] :=
    W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing
  let ψ_V : Isogeny (W⁄L').toAffine (V⁄L').toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny W.toAffine Φ).map (algebraMap L L')
  let ψ_Vres : Isogeny (Wres⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res).map (algebraMap 𝓀[L] 𝓀[L'])
  let R_res : Fin 5 → (V_res⁄𝓀[L']).toAffine.Point :=
    fun i ↦ (Hom.ofIsogeny ψ_Vres).pointMap (Q_res i)
  let Φ' : AddSubgroup ((W⁄L').toAffine⁄L').toAffine.Point :=
    Φ.map (mapAlongSelfHom W.toAffine (algebraMap L L'))
  have _ : Finite Φ' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image _)
  let Φ_res' : AddSubgroup ((Wres⁄𝓀[L']).toAffine⁄𝓀[L']).toAffine.Point :=
    Φ_res.map (mapAlongSelfHom Wres.toAffine (algebraMap 𝓀[L] 𝓀[L']))
  have _ : Finite Φ_res' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp hΦ_res_fin).image _)
  have hψV_XY :
      ψ_V.fieldPullback (V⁄L').toAffine.genericX = (W⁄L').toAffine.veluX Φ' ∧
      ψ_V.fieldPullback (V⁄L').toAffine.genericY = (W⁄L').toAffine.veluY Φ' :=
    fieldPullback_map_veluX_veluY (algebraMap L L') W.toAffine V.toAffine Φ _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  have hψVres_XY :
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericX =
        (Wres⁄𝓀[L']).toAffine.veluX Φ_res' ∧
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericY =
        (Wres⁄𝓀[L']).toAffine.veluY Φ_res' :=
    fieldPullback_map_veluX_veluY (algebraMap 𝓀[L] 𝓀[L'])
      Wres.toAffine V_res.toAffine Φ_res _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  let eΦ_L : Φ ≃ Φ_res := Equiv.ofBijective
    (fun R : Φ ↦ (⟨redSelf R.val, ⟨R.val, R.property, rfl⟩⟩ : Φ_res))
    ⟨fun R₁ R₂ h ↦ by
      have h1 := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).injective
        (congrArg Subtype.val h)
      have h2 := reductionHom_inj_on_torsion W hNL
        (P₁ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R₁.val)
        (P₂ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R₂.val)
        (by rw [← map_nsmul, hΦ_tor R₁, map_zero])
        (by rw [← map_nsmul, hΦ_tor R₂, map_zero]) h1
      exact Subtype.ext
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm.injective h2),
     by rintro ⟨_, R, hR, rfl⟩; exact ⟨⟨R, hR⟩, rfl⟩⟩
  have heΦ_L : ∀ R : Φ,
      WeierstrassCurve.Affine.Point.reductionHom (valuation L)
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ_L R).val :=
    fun R ↦ (AddEquiv.symm_apply_apply _ _).symm
  obtain ⟨eΦ', heΦ'⟩ := exists_velu_ker_equiv_baseChange W hWL'_red Φ Φ_res eΦ_L heΦ_L
  have h5_exists : ∀ i : Fin 5, ∃ xV yV : 𝒪[L'],
      (Hom.ofIsogeny ψ_V).pointMap (Q_lift i) ≠ 0 ∧
      algebraMap 𝒪[L'] L' xV = ((Hom.ofIsogeny ψ_V).pointMap (Q_lift i)).xCoord ∧
      algebraMap 𝒪[L'] L' yV = ((Hom.ofIsogeny ψ_V).pointMap (Q_lift i)).yCoord ∧
      residue 𝒪[L'] xV = (R_res i).xCoord ∧
      residue 𝒪[L'] yV = (R_res i).yCoord := fun i ↦ by
    have hQres_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf (Wres⁄𝓀[L']).toAffine
        (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point) hWL'_red
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L') (Q_lift i))) ∉
        Φ_res' := by
      rw [hQ_lift i, ← pointMap_velu_eq_zero_iff Φ_res' ψ_Vres hψVres_XY.1 (Q_res i)]
      exact hR_res_ne i
    obtain ⟨xV, yV, hne, -, hx, hy, hrx, hry⟩ := velu_pointMap_reduction hWL'_red Φ' Φ_res'
      eΦ' heΦ' ψ_V hψV_XY.1 hψV_XY.2 ψ_Vres hψVres_XY.1 hψVres_XY.2 (Q_lift i) hQres_not
    rw [hQ_lift i] at hrx hry
    exact ⟨xV, yV, hne, hx, hy, hrx, hry⟩
  choose x_int y_int h5_spec using h5_exists
  have hV_eq : ∀ i, (V⁄L').toAffine.Equation (algebraMap 𝒪[L'] L' (x_int i))
      (algebraMap 𝒪[L'] L' (y_int i)) := fun i ↦ by
    rw [(h5_spec i).2.1, (h5_spec i).2.2.1]
    exact equation_xCoord_yCoord_of_ne_zero (h5_spec i).1
  have hVres_eq : ∀ i, (V_res⁄𝓀[L']).toAffine.Equation (residue 𝒪[L'] (x_int i))
      (residue 𝒪[L'] (y_int i)) := fun i ↦ by
    rw [(h5_spec i).2.2.2.1, (h5_spec i).2.2.2.2]
    exact equation_xCoord_yCoord_of_ne_zero (hR_res_ne i)
  have hdet_int : (Matrix.of fun i ↦
      curveRow (residue 𝒪[L'] (x_int i)) (residue 𝒪[L'] (y_int i))).det ≠ 0 := by
    have : (Matrix.of fun i ↦
          curveRow (residue 𝒪[L'] (x_int i)) (residue 𝒪[L'] (y_int i))) =
        Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord := by
      ext i j; simp [(h5_spec i).2.2.2.1, (h5_spec i).2.2.2.2]
    rwa [this]
  obtain ⟨V_int, hV_int_base, hV_int_red⟩ :=
    exists_integralModel_of_five_points (V⁄L') (V_res⁄𝓀[L']) x_int y_int
      hV_eq hVres_eq hdet_int
  have _ : IsIntegral 𝒪[L'] (V⁄L') := ⟨V_int, hV_int_base.symm⟩
  have hV_im : integralModel 𝒪[L'] (V⁄L') = V_int :=
    integralModel_eq_of_baseChange_eq hV_int_base
  have hV_int_unitΔ : IsUnit V_int.Δ := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_Δ, hV_int_red]
    have : (V_res⁄𝓀[L']).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
    exact this.isUnit.ne_zero
  have hV_good : (V⁄L').HasGoodReduction 𝒪[L'] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L'] (V⁄L')).2 (by rwa [hV_im])
  have _ : IsMinimal 𝒪[L'] (V⁄L') := hV_good.toIsMinimal
  have hV'_ell : (V⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  let D' : VariableChange L' := D.baseChange L'
  have hD' : D' • (V⁄L') = W⁄L' := by
    rw [show D' = D.map (algebraMap L L') from rfl, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, map_variableChange]
    exact congrArg (WeierstrassCurve.map · (algebraMap L L')) hD
  obtain ⟨D_int, hD_int_base, hD_int_smul⟩ :=
    VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul 𝒪[L'] D' hD'
  have hD_res : (D_int.map (residue 𝒪[L'])) • (V_res⁄𝓀[L']).toAffine =
      ((W⁄L').reduction 𝒪[L']).toAffine := by
    have h1 := congrArg (WeierstrassCurve.map · (residue 𝒪[L'])) hD_int_smul
    rw [← map_variableChange, hV_im, hV_int_red] at h1
    exact congrArg WeierstrassCurve.toAffine h1
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL'_ell, hWL'_min, hWL'_intEll,
    Φ_res, hΦ_res_fin, D_int, eΦ', hΦ_res_tor, hD_int_base, hD_res, heΦ'⟩

/-- Generalisation of stage 2 to a target curve `W'` with good reduction. -/
theorem exists_reduced_velu_model_isogeny.{u}
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
    (W : WeierstrassCurve L) [W.IsElliptic]
    [IsMinimal 𝒪[L] W] [(integralModel 𝒪[L] W).IsElliptic]
    [(W.reduction 𝒪[L]).IsElliptic]
    (W' : WeierstrassCurve L) [W'.IsElliptic] [IsMinimal 𝒪[L] W']
    [(integralModel 𝒪[L] W').IsElliptic]
    {N : ℕ} (hNL : (N : 𝓀[L]) ≠ 0)
    (Φ : AddSubgroup (W.toAffine⁄L).toAffine.Point) [Finite Φ]
    (hΦ_tor : ∀ R : Φ, N • R.val = 0)
    (D : VariableChange L)
    (hD : D • WeierstrassCurve.Affine.veluCurve W.toAffine Φ = W'.toAffine) :
    ∃ (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : (W⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (W⁄L'))
      (_ : (integralModel 𝒪[L'] (W⁄L')).IsElliptic)
      (_ : (W'⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (W'⁄L'))
      (_ : (integralModel 𝒪[L'] (W'⁄L')).IsElliptic)
      (Φ_res : AddSubgroup ((W.reduction 𝒪[L]).toAffine⁄𝓀[L]).toAffine.Point)
      (_ : Finite Φ_res) (D_int : VariableChange 𝒪[L'])
      (eΦ' : ↥(Φ.map (mapAlongSelfHom W.toAffine (algebraMap L L'))) ≃
        ↥(Φ_res.map
          (mapAlongSelfHom (W.reduction 𝒪[L]).toAffine (algebraMap 𝓀[L] 𝓀[L'])))),
      (∀ R : Φ_res, N • R.val = 0) ∧
      D_int.baseChange L' = D.baseChange L' ∧
      (D_int.map (residue 𝒪[L'])) •
        ((WeierstrassCurve.Affine.veluCurve
          (W.reduction 𝒪[L]).toAffine Φ_res)⁄𝓀[L']).toAffine =
        ((W'⁄L').reduction 𝒪[L']).toAffine ∧
      (∀ R,
        AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point)
          (W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing)
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L')
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
              (W⁄L').toAffine).symm R.val)) =
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((W.reduction 𝒪[L])⁄𝓀[L']).toAffine).symm (eΦ' R).val) := by
  let V : WeierstrassCurve L := WeierstrassCurve.Affine.veluCurve W.toAffine Φ
  have hV_ell : V.IsElliptic := WeierstrassCurve.Affine.isElliptic_veluCurve W.toAffine Φ
  let Wres : WeierstrassCurve 𝓀[L] := W.reduction 𝒪[L]
  let redL : W.toAffine.Point →+ Wres.toAffine.Point :=
    WeierstrassCurve.Affine.Point.reductionHom (valuation L)
  let redSelf : (W.toAffine⁄L).toAffine.Point →+ (Wres.toAffine⁄𝓀[L]).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).toAddMonoidHom.comp
      (redL.comp (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom)
  let Φ_res : AddSubgroup (Wres.toAffine⁄𝓀[L]).toAffine.Point := Φ.map redSelf
  have hΦ_res_fin : Finite Φ_res := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image redSelf)
  have hΦ_res_tor : ∀ R : Φ_res, N • R.val = 0 := by
    rintro ⟨_, R, hR, rfl⟩
    rw [← map_nsmul, hΦ_tor ⟨R, hR⟩, map_zero]
  let V_res : WeierstrassCurve 𝓀[L] := WeierstrassCurve.Affine.veluCurve Wres.toAffine Φ_res
  have hVres_ell : V_res.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve Wres.toAffine Φ_res
  obtain ⟨L', _, _, _, _, _, _, _, _, _, hWL'_ell, hWL'_min, hWL'_intEll,
      Q_res, Q_lift, hQ_lift, hR_res_ne, hM_res_det⟩ :=
    exists_unramified_five_points_lifting W Φ_res
  have hWL'_red : (W⁄L').reduction 𝒪[L'] = Wres⁄𝓀[L'] :=
    W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing
  let ψ_V : Isogeny (W⁄L').toAffine (V⁄L').toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny W.toAffine Φ).map (algebraMap L L')
  let ψ_Vres : Isogeny (Wres⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res).map (algebraMap 𝓀[L] 𝓀[L'])
  let R_res : Fin 5 → (V_res⁄𝓀[L']).toAffine.Point :=
    fun i ↦ (Hom.ofIsogeny ψ_Vres).pointMap (Q_res i)
  let Φ' : AddSubgroup ((W⁄L').toAffine⁄L').toAffine.Point :=
    Φ.map (mapAlongSelfHom W.toAffine (algebraMap L L'))
  have _ : Finite Φ' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image _)
  let Φ_res' : AddSubgroup ((Wres⁄𝓀[L']).toAffine⁄𝓀[L']).toAffine.Point :=
    Φ_res.map (mapAlongSelfHom Wres.toAffine (algebraMap 𝓀[L] 𝓀[L']))
  have _ : Finite Φ_res' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp hΦ_res_fin).image _)
  have hψV_XY :
      ψ_V.fieldPullback (V⁄L').toAffine.genericX = (W⁄L').toAffine.veluX Φ' ∧
      ψ_V.fieldPullback (V⁄L').toAffine.genericY = (W⁄L').toAffine.veluY Φ' :=
    fieldPullback_map_veluX_veluY (algebraMap L L') W.toAffine V.toAffine Φ _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  have hψVres_XY :
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericX =
        (Wres⁄𝓀[L']).toAffine.veluX Φ_res' ∧
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericY =
        (Wres⁄𝓀[L']).toAffine.veluY Φ_res' :=
    fieldPullback_map_veluX_veluY (algebraMap 𝓀[L] 𝓀[L'])
      Wres.toAffine V_res.toAffine Φ_res _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  let eΦ_L : Φ ≃ Φ_res := Equiv.ofBijective
    (fun R : Φ ↦ (⟨redSelf R.val, ⟨R.val, R.property, rfl⟩⟩ : Φ_res))
    ⟨fun R₁ R₂ h ↦ by
      have h1 := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).injective
        (congrArg Subtype.val h)
      have h2 := reductionHom_inj_on_torsion W hNL
        (P₁ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R₁.val)
        (P₂ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R₂.val)
        (by rw [← map_nsmul, hΦ_tor R₁, map_zero])
        (by rw [← map_nsmul, hΦ_tor R₂, map_zero]) h1
      exact Subtype.ext
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm.injective h2),
     by rintro ⟨_, R, hR, rfl⟩; exact ⟨⟨R, hR⟩, rfl⟩⟩
  have heΦ_L : ∀ R : Φ,
      WeierstrassCurve.Affine.Point.reductionHom (valuation L)
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ_L R).val :=
    fun R ↦ (AddEquiv.symm_apply_apply _ _).symm
  obtain ⟨eΦ', heΦ'⟩ := exists_velu_ker_equiv_baseChange W hWL'_red Φ Φ_res eΦ_L heΦ_L
  have h5_exists : ∀ i : Fin 5, ∃ xV yV : 𝒪[L'],
      (Hom.ofIsogeny ψ_V).pointMap (Q_lift i) ≠ 0 ∧
      algebraMap 𝒪[L'] L' xV = ((Hom.ofIsogeny ψ_V).pointMap (Q_lift i)).xCoord ∧
      algebraMap 𝒪[L'] L' yV = ((Hom.ofIsogeny ψ_V).pointMap (Q_lift i)).yCoord ∧
      residue 𝒪[L'] xV = (R_res i).xCoord ∧
      residue 𝒪[L'] yV = (R_res i).yCoord := fun i ↦ by
    have hQres_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf (Wres⁄𝓀[L']).toAffine
        (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point) hWL'_red
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L') (Q_lift i))) ∉
        Φ_res' := by
      rw [hQ_lift i, ← pointMap_velu_eq_zero_iff Φ_res' ψ_Vres hψVres_XY.1 (Q_res i)]
      exact hR_res_ne i
    obtain ⟨xV, yV, hne, -, hx, hy, hrx, hry⟩ := velu_pointMap_reduction hWL'_red Φ' Φ_res'
      eΦ' heΦ' ψ_V hψV_XY.1 hψV_XY.2 ψ_Vres hψVres_XY.1 hψVres_XY.2 (Q_lift i) hQres_not
    rw [hQ_lift i] at hrx hry
    exact ⟨xV, yV, hne, hx, hy, hrx, hry⟩
  choose x_int y_int h5_spec using h5_exists
  have hV_eq : ∀ i, (V⁄L').toAffine.Equation (algebraMap 𝒪[L'] L' (x_int i))
      (algebraMap 𝒪[L'] L' (y_int i)) := fun i ↦ by
    rw [(h5_spec i).2.1, (h5_spec i).2.2.1]
    exact equation_xCoord_yCoord_of_ne_zero (h5_spec i).1
  have hVres_eq : ∀ i, (V_res⁄𝓀[L']).toAffine.Equation (residue 𝒪[L'] (x_int i))
      (residue 𝒪[L'] (y_int i)) := fun i ↦ by
    rw [(h5_spec i).2.2.2.1, (h5_spec i).2.2.2.2]
    exact equation_xCoord_yCoord_of_ne_zero (hR_res_ne i)
  have hdet_int : (Matrix.of fun i ↦
      curveRow (residue 𝒪[L'] (x_int i)) (residue 𝒪[L'] (y_int i))).det ≠ 0 := by
    have : (Matrix.of fun i ↦
          curveRow (residue 𝒪[L'] (x_int i)) (residue 𝒪[L'] (y_int i))) =
        Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord := by
      ext i j; simp [(h5_spec i).2.2.2.1, (h5_spec i).2.2.2.2]
    rwa [this]
  obtain ⟨V_int, hV_int_base, hV_int_red⟩ :=
    exists_integralModel_of_five_points (V⁄L') (V_res⁄𝓀[L']) x_int y_int
      hV_eq hVres_eq hdet_int
  have _ : IsIntegral 𝒪[L'] (V⁄L') := ⟨V_int, hV_int_base.symm⟩
  have hV_im : integralModel 𝒪[L'] (V⁄L') = V_int :=
    integralModel_eq_of_baseChange_eq hV_int_base
  have hV_int_unitΔ : IsUnit V_int.Δ := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_Δ, hV_int_red]
    have : (V_res⁄𝓀[L']).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
    exact this.isUnit.ne_zero
  have hV_good : (V⁄L').HasGoodReduction 𝒪[L'] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L'] (V⁄L')).2 (by rwa [hV_im])
  have _ : IsMinimal 𝒪[L'] (V⁄L') := hV_good.toIsMinimal
  have hV'_ell : (V⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hW'L'_ell : (W'⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hW'L'_min : IsMinimal 𝒪[L'] (W'⁄L') := isMinimal_baseChange_of_isUnramified W'
  have hW'_good : W'.HasGoodReduction 𝒪[L] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] W').2
      ‹(integralModel 𝒪[L] W').IsElliptic›.isUnit
  have hW'L'_good : (W'⁄L').HasGoodReduction 𝒪[L'] :=
    (hasGoodReduction_baseChange_iff 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing W').2
      hW'_good
  have hW'L'_intEll : (integralModel 𝒪[L'] (W'⁄L')).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L'] (W'⁄L')).1 hW'L'_good⟩
  let D' : VariableChange L' := D.baseChange L'
  have hD' : D' • (V⁄L') = W'⁄L' := by
    rw [show D' = D.map (algebraMap L L') from rfl, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, map_variableChange]
    exact congrArg (WeierstrassCurve.map · (algebraMap L L')) hD
  obtain ⟨D_int, hD_int_base, hD_int_smul⟩ :=
    VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul 𝒪[L'] D' hD'
  have hD_res : (D_int.map (residue 𝒪[L'])) • (V_res⁄𝓀[L']).toAffine =
      ((W'⁄L').reduction 𝒪[L']).toAffine := by
    have h1 := congrArg (WeierstrassCurve.map · (residue 𝒪[L'])) hD_int_smul
    rw [← map_variableChange, hV_im, hV_int_red] at h1
    exact congrArg WeierstrassCurve.toAffine h1
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL'_ell, hWL'_min, hWL'_intEll,
    hW'L'_ell, hW'L'_min, hW'L'_intEll, Φ_res, hΦ_res_fin, D_int, eΦ', hΦ_res_tor, hD_int_base, hD_res, heΦ'⟩

private lemma reductionHom_comm_velu_variableChange
    {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [DecidableEq M] [DecidableEq 𝓀[M]]
    {W V : WeierstrassCurve M} [W.IsElliptic] [V.IsElliptic]
    [IsMinimal 𝒪[M] W] [(integralModel 𝒪[M] W).IsElliptic]
    {Wres Vres : WeierstrassCurve 𝓀[M]} [Wres.IsElliptic] [Vres.IsElliptic]
    (hred : W.reduction 𝒪[M] = Wres)
    (Φ : AddSubgroup (W.toAffine⁄M).toAffine.Point) [Finite Φ]
    (Φ_res : AddSubgroup (Wres.toAffine⁄𝓀[M]).toAffine.Point) [Finite Φ_res]
    (eΦ : Φ ≃ Φ_res)
    (heΦ : ∀ R : Φ,
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
          ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val)) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ R).val)
    (ψ_V : Isogeny W.toAffine V.toAffine)
    (hψV_X : ψ_V.fieldPullback V.toAffine.genericX = W.toAffine.veluX Φ)
    (hψV_Y : ψ_V.fieldPullback V.toAffine.genericY = W.toAffine.veluY Φ)
    (ψ_Vres : Isogeny Wres.toAffine Vres.toAffine)
    (hψVres_X : ψ_Vres.fieldPullback Vres.toAffine.genericX = Wres.toAffine.veluX Φ_res)
    (hψVres_Y : ψ_Vres.fieldPullback Vres.toAffine.genericY = Wres.toAffine.veluY Φ_res)
    (D_int : VariableChange 𝒪[M])
    (hD : D_int.baseChange M • V.toAffine = W.toAffine)
    (hD_res : (D_int.map (residue 𝒪[M])) • Vres.toAffine = Wres.toAffine)
    (Q : W.toAffine.Point)
    (hQbar_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine
      (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M) Q)) ∉ Φ_res) :
    let eW : (W.reduction 𝒪[M]).toAffine.Point ≃+ Wres.toAffine.Point :=
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
    let redM : W.toAffine.Point →+ Wres.toAffine.Point :=
      eW.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.reductionHom (valuation M))
    let φ : Hom W.toAffine W.toAffine :=
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange M) hD)).comp
        (Hom.ofIsogeny ψ_V)
    let φ_res : Hom Wres.toAffine Wres.toAffine :=
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.map (residue 𝒪[M])) hD_res)).comp
        (Hom.ofIsogeny ψ_Vres)
    redM (φ.pointMap Q) = φ_res.pointMap (redM Q) := by
  intro eW redM φ φ_res
  let DM : VariableChange M := D_int.baseChange M
  let D_resM : VariableChange 𝓀[M] := D_int.map (residue 𝒪[M])
  obtain ⟨xV_int, yV_int, hVQ_ne, hVQbar_ne, hxV_val, hyV_val, hxV_res, hyV_res⟩ :=
    velu_pointMap_reduction hred Φ Φ_res eΦ heΦ ψ_V hψV_X hψV_Y ψ_Vres hψVres_X hψVres_Y
      Q hQbar_not
  rcases hPV : (Hom.ofIsogeny ψ_V).pointMap Q with _ | ⟨xV, yV, hPV_ns⟩
  · exact (hVQ_ne hPV).elim
  · rcases hPVbar : (Hom.ofIsogeny ψ_Vres).pointMap (redM Q) with _ | ⟨xVb, yVb, hPVb_ns⟩
    · exact (hVQbar_ne hPVbar).elim
    · rw [hPV, WeierstrassCurve.Affine.Point.xCoord_some] at hxV_val
      rw [hPV, WeierstrassCurve.Affine.Point.yCoord_some] at hyV_val
      change residue 𝒪[M] xV_int = ((Hom.ofIsogeny ψ_Vres).pointMap (redM Q)).xCoord at hxV_res
      change residue 𝒪[M] yV_int = ((Hom.ofIsogeny ψ_Vres).pointMap (redM Q)).yCoord at hyV_res
      rw [hPVbar, WeierstrassCurve.Affine.Point.xCoord_some] at hxV_res
      rw [hPVbar, WeierstrassCurve.Affine.Point.yCoord_some] at hyV_res
      obtain ⟨hφQ_ne, hφQ_x, hφQ_y⟩ := pointMap_variableChangeIsogeny_some DM hD hPV_ns
      obtain ⟨hφQb_ne, hφQb_x, hφQb_y⟩ :=
        pointMap_variableChangeIsogeny_some D_resM hD_res hPVb_ns
      let x'_int : 𝒪[M] := (D_int⁻¹.u : 𝒪[M]) ^ 2 * xV_int + D_int⁻¹.r
      let y'_int : 𝒪[M] := (D_int⁻¹.u : 𝒪[M]) ^ 3 * yV_int +
        (D_int⁻¹.u : 𝒪[M]) ^ 2 * D_int⁻¹.s * xV_int + D_int⁻¹.t
      have hinv_base : D_int⁻¹.baseChange M = DM⁻¹ :=
        map_inv (VariableChange.mapHom (algebraMap 𝒪[M] M)) D_int
      have hinv_res : D_int⁻¹.map (residue 𝒪[M]) = D_resM⁻¹ :=
        map_inv (VariableChange.mapHom (residue 𝒪[M])) D_int
      have hu_base : (DM⁻¹.u : M) = algebraMap 𝒪[M] M (D_int⁻¹.u : 𝒪[M]) := by
        rw [← hinv_base]; rfl
      have hr_base : DM⁻¹.r = algebraMap 𝒪[M] M D_int⁻¹.r := by rw [← hinv_base]; rfl
      have hs_base : DM⁻¹.s = algebraMap 𝒪[M] M D_int⁻¹.s := by rw [← hinv_base]; rfl
      have ht_base : DM⁻¹.t = algebraMap 𝒪[M] M D_int⁻¹.t := by rw [← hinv_base]; rfl
      have hu_res : (D_resM⁻¹.u : 𝓀[M]) = residue 𝒪[M] (D_int⁻¹.u : 𝒪[M]) := by
        rw [← hinv_res]; rfl
      have hr_res : D_resM⁻¹.r = residue 𝒪[M] D_int⁻¹.r := by rw [← hinv_res]; rfl
      have hs_res : D_resM⁻¹.s = residue 𝒪[M] D_int⁻¹.s := by rw [← hinv_res]; rfl
      have ht_res : D_resM⁻¹.t = residue 𝒪[M] D_int⁻¹.t := by rw [← hinv_res]; rfl
      have hx'_val : algebraMap 𝒪[M] M x'_int = (φ.pointMap Q).xCoord := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV, hφQ_x, hu_base, hr_base]
        simp only [x'_int, map_add, map_mul, map_pow, hxV_val]
      have hy'_val : algebraMap 𝒪[M] M y'_int = (φ.pointMap Q).yCoord := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV, hφQ_y, hu_base, hs_base, ht_base]
        simp only [y'_int, map_add, map_mul, map_pow, hxV_val, hyV_val]
      have hx'_res : residue 𝒪[M] x'_int = (φ_res.pointMap (redM Q)).xCoord := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar, hφQb_x, hu_res, hr_res]
        simp only [x'_int, map_add, map_mul, map_pow, hxV_res]
      have hy'_res : residue 𝒪[M] y'_int = (φ_res.pointMap (redM Q)).yCoord := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar, hφQb_y, hu_res, hs_res, ht_res]
        simp only [y'_int, map_add, map_mul, map_pow, hxV_res, hyV_res]
      have hφQ_ne' : φ.pointMap Q ≠ 0 := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV]; exact hφQ_ne
      have hφQb_ne' : φ_res.pointMap (redM Q) ≠ 0 := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar]; exact hφQb_ne
      have hred_φQ_ne :
          WeierstrassCurve.Affine.Point.reductionHom (valuation M) (φ.pointMap Q) ≠ 0 := by
        intro h0
        rcases (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff (valuation M) _).1 h0
          with h1 | h1
        · exact hφQ_ne' h1
        · rw [← hx'_val] at h1
          exact h1.not_ge ((Valuation.mem_integer_iff (valuation M) _).1 x'_int.property)
      have hred_coords := (reductionHom_coords_of_ne_zero hred_φQ_ne).2.2.2
        (by rw [← hx'_val]; exact x'_int.property) (by rw [← hy'_val]; exact y'_int.property)
      rcases hLHS : redM (φ.pointMap Q) with _ | ⟨x₁, y₁, h₁⟩
      · rw [← WeierstrassCurve.Affine.Point.zero_def] at hLHS
        dsimp only [redM, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hLHS
        exact (hred_φQ_ne (eW.injective (hLHS.trans (map_zero eW).symm))).elim
      · rcases hRHS : φ_res.pointMap (redM Q) with _ | ⟨x₂, y₂, h₂⟩
        · exact (hφQb_ne' hRHS).elim
        · have hx12 : x₁ = x₂ := by
            have hl : x₁ = residue 𝒪[M] x'_int := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.xCoord hLHS
              rw [WeierstrassCurve.Affine.Point.xCoord_some] at h1
              have h2 : (redM (φ.pointMap Q)).xCoord =
                  (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
                    (φ.pointMap Q)).xCoord :=
                xCoord_cast_eq hred _
              rw [← h1, h2, ← hred_coords.1]
              exact congrArg (residue 𝒪[M]) (Subtype.ext hx'_val.symm)
            rw [hl, hx'_res, hRHS, WeierstrassCurve.Affine.Point.xCoord_some]
          have hy12 : y₁ = y₂ := by
            have hl : y₁ = residue 𝒪[M] y'_int := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.yCoord hLHS
              rw [WeierstrassCurve.Affine.Point.yCoord_some] at h1
              have h2 : (redM (φ.pointMap Q)).yCoord =
                  (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
                    (φ.pointMap Q)).yCoord :=
                yCoord_cast_eq hred _
              rw [← h1, h2, ← hred_coords.2]
              exact congrArg (residue 𝒪[M]) (Subtype.ext hy'_val.symm)
            rw [hl, hy'_res, hRHS, WeierstrassCurve.Affine.Point.yCoord_some]
          subst hx12; subst hy12; rfl



/-- Generalisation of the point compatibility to a target curve `W'`. -/
theorem reductionHom_comm_velu_variableChange_isogeny
    {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [DecidableEq M] [DecidableEq 𝓀[M]]
    {W V W' : WeierstrassCurve M} [W.IsElliptic] [V.IsElliptic] [W'.IsElliptic]
    [IsMinimal 𝒪[M] W] [(integralModel 𝒪[M] W).IsElliptic]
    [IsMinimal 𝒪[M] W'] [(integralModel 𝒪[M] W').IsElliptic]
    {Wres Vres W'res : WeierstrassCurve 𝓀[M]} [Wres.IsElliptic] [Vres.IsElliptic]
    [W'res.IsElliptic]
    (hred : W.reduction 𝒪[M] = Wres) (hred' : W'.reduction 𝒪[M] = W'res)
    (Φ : AddSubgroup (W.toAffine⁄M).toAffine.Point) [Finite Φ]
    (Φ_res : AddSubgroup (Wres.toAffine⁄𝓀[M]).toAffine.Point) [Finite Φ_res]
    (eΦ : Φ ≃ Φ_res)
    (heΦ : ∀ R : Φ,
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
          ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val)) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ R).val)
    (ψ_V : Isogeny W.toAffine V.toAffine)
    (hψV_X : ψ_V.fieldPullback V.toAffine.genericX = W.toAffine.veluX Φ)
    (hψV_Y : ψ_V.fieldPullback V.toAffine.genericY = W.toAffine.veluY Φ)
    (ψ_Vres : Isogeny Wres.toAffine Vres.toAffine)
    (hψVres_X : ψ_Vres.fieldPullback Vres.toAffine.genericX = Wres.toAffine.veluX Φ_res)
    (hψVres_Y : ψ_Vres.fieldPullback Vres.toAffine.genericY = Wres.toAffine.veluY Φ_res)
    (D_int : VariableChange 𝒪[M])
    (hD : D_int.baseChange M • V.toAffine = W'.toAffine)
    (hD_res : (D_int.map (residue 𝒪[M])) • Vres.toAffine = W'res.toAffine)
    (Q : W.toAffine.Point)
    (hQbar_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine
      (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M) Q)) ∉ Φ_res) :
    let eW : (W.reduction 𝒪[M]).toAffine.Point ≃+ Wres.toAffine.Point :=
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
    let redM : W.toAffine.Point →+ Wres.toAffine.Point :=
      eW.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.reductionHom (valuation M))
    let eW' : (W'.reduction 𝒪[M]).toAffine.Point ≃+ W'res.toAffine.Point :=
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred'
    let redM' : W'.toAffine.Point →+ W'res.toAffine.Point :=
      eW'.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.reductionHom (valuation M))
    let φ : Hom W.toAffine W'.toAffine :=
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange M) hD)).comp
        (Hom.ofIsogeny ψ_V)
    let φ_res : Hom Wres.toAffine W'res.toAffine :=
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.map (residue 𝒪[M])) hD_res)).comp
        (Hom.ofIsogeny ψ_Vres)
    redM' (φ.pointMap Q) = φ_res.pointMap (redM Q) := by
  intro eW redM eW' redM' φ φ_res
  let DM : VariableChange M := D_int.baseChange M
  let D_resM : VariableChange 𝓀[M] := D_int.map (residue 𝒪[M])
  obtain ⟨xV_int, yV_int, hVQ_ne, hVQbar_ne, hxV_val, hyV_val, hxV_res, hyV_res⟩ :=
    velu_pointMap_reduction hred Φ Φ_res eΦ heΦ ψ_V hψV_X hψV_Y ψ_Vres hψVres_X hψVres_Y
      Q hQbar_not
  rcases hPV : (Hom.ofIsogeny ψ_V).pointMap Q with _ | ⟨xV, yV, hPV_ns⟩
  · exact (hVQ_ne hPV).elim
  · rcases hPVbar : (Hom.ofIsogeny ψ_Vres).pointMap (redM Q) with _ | ⟨xVb, yVb, hPVb_ns⟩
    · exact (hVQbar_ne hPVbar).elim
    · rw [hPV, WeierstrassCurve.Affine.Point.xCoord_some] at hxV_val
      rw [hPV, WeierstrassCurve.Affine.Point.yCoord_some] at hyV_val
      change residue 𝒪[M] xV_int = ((Hom.ofIsogeny ψ_Vres).pointMap (redM Q)).xCoord at hxV_res
      change residue 𝒪[M] yV_int = ((Hom.ofIsogeny ψ_Vres).pointMap (redM Q)).yCoord at hyV_res
      rw [hPVbar, WeierstrassCurve.Affine.Point.xCoord_some] at hxV_res
      rw [hPVbar, WeierstrassCurve.Affine.Point.yCoord_some] at hyV_res
      obtain ⟨hφQ_ne, hφQ_x, hφQ_y⟩ := pointMap_variableChangeIsogeny_some DM hD hPV_ns
      obtain ⟨hφQb_ne, hφQb_x, hφQb_y⟩ :=
        pointMap_variableChangeIsogeny_some D_resM hD_res hPVb_ns
      let x'_int : 𝒪[M] := (D_int⁻¹.u : 𝒪[M]) ^ 2 * xV_int + D_int⁻¹.r
      let y'_int : 𝒪[M] := (D_int⁻¹.u : 𝒪[M]) ^ 3 * yV_int +
        (D_int⁻¹.u : 𝒪[M]) ^ 2 * D_int⁻¹.s * xV_int + D_int⁻¹.t
      have hinv_base : D_int⁻¹.baseChange M = DM⁻¹ :=
        map_inv (VariableChange.mapHom (algebraMap 𝒪[M] M)) D_int
      have hinv_res : D_int⁻¹.map (residue 𝒪[M]) = D_resM⁻¹ :=
        map_inv (VariableChange.mapHom (residue 𝒪[M])) D_int
      have hu_base : (DM⁻¹.u : M) = algebraMap 𝒪[M] M (D_int⁻¹.u : 𝒪[M]) := by
        rw [← hinv_base]; rfl
      have hr_base : DM⁻¹.r = algebraMap 𝒪[M] M D_int⁻¹.r := by rw [← hinv_base]; rfl
      have hs_base : DM⁻¹.s = algebraMap 𝒪[M] M D_int⁻¹.s := by rw [← hinv_base]; rfl
      have ht_base : DM⁻¹.t = algebraMap 𝒪[M] M D_int⁻¹.t := by rw [← hinv_base]; rfl
      have hu_res : (D_resM⁻¹.u : 𝓀[M]) = residue 𝒪[M] (D_int⁻¹.u : 𝒪[M]) := by
        rw [← hinv_res]; rfl
      have hr_res : D_resM⁻¹.r = residue 𝒪[M] D_int⁻¹.r := by rw [← hinv_res]; rfl
      have hs_res : D_resM⁻¹.s = residue 𝒪[M] D_int⁻¹.s := by rw [← hinv_res]; rfl
      have ht_res : D_resM⁻¹.t = residue 𝒪[M] D_int⁻¹.t := by rw [← hinv_res]; rfl
      have hx'_val : algebraMap 𝒪[M] M x'_int = (φ.pointMap Q).xCoord := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV, hφQ_x, hu_base, hr_base]
        simp only [x'_int, map_add, map_mul, map_pow, hxV_val]
      have hy'_val : algebraMap 𝒪[M] M y'_int = (φ.pointMap Q).yCoord := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV, hφQ_y, hu_base, hs_base, ht_base]
        simp only [y'_int, map_add, map_mul, map_pow, hxV_val, hyV_val]
      have hx'_res : residue 𝒪[M] x'_int = (φ_res.pointMap (redM Q)).xCoord := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar, hφQb_x, hu_res, hr_res]
        simp only [x'_int, map_add, map_mul, map_pow, hxV_res]
      have hy'_res : residue 𝒪[M] y'_int = (φ_res.pointMap (redM Q)).yCoord := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar, hφQb_y, hu_res, hs_res, ht_res]
        simp only [y'_int, map_add, map_mul, map_pow, hxV_res, hyV_res]
      have hφQ_ne' : φ.pointMap Q ≠ 0 := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV]; exact hφQ_ne
      have hφQb_ne' : φ_res.pointMap (redM Q) ≠ 0 := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar]; exact hφQb_ne
      have hred_φQ_ne :
          WeierstrassCurve.Affine.Point.reductionHom (valuation M) (φ.pointMap Q) ≠ 0 := by
        intro h0
        rcases (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff (valuation M) _).1 h0
          with h1 | h1
        · exact hφQ_ne' h1
        · rw [← hx'_val] at h1
          exact h1.not_ge ((Valuation.mem_integer_iff (valuation M) _).1 x'_int.property)
      have hred_coords := (reductionHom_coords_of_ne_zero hred_φQ_ne).2.2.2
        (by rw [← hx'_val]; exact x'_int.property) (by rw [← hy'_val]; exact y'_int.property)
      rcases hLHS : redM' (φ.pointMap Q) with _ | ⟨x₁, y₁, h₁⟩
      · rw [← WeierstrassCurve.Affine.Point.zero_def] at hLHS
        dsimp only [redM', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hLHS
        exact (hred_φQ_ne (eW'.injective (hLHS.trans (map_zero eW').symm))).elim
      · rcases hRHS : φ_res.pointMap (redM Q) with _ | ⟨x₂, y₂, h₂⟩
        · exact (hφQb_ne' hRHS).elim
        · have hx12 : x₁ = x₂ := by
            have hl : x₁ = residue 𝒪[M] x'_int := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.xCoord hLHS
              rw [WeierstrassCurve.Affine.Point.xCoord_some] at h1
              have h2 : (redM' (φ.pointMap Q)).xCoord =
                  (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
                    (φ.pointMap Q)).xCoord :=
                xCoord_cast_eq hred' _
              rw [← h1, h2, ← hred_coords.1]
              exact congrArg (residue 𝒪[M]) (Subtype.ext hx'_val.symm)
            rw [hl, hx'_res, hRHS, WeierstrassCurve.Affine.Point.xCoord_some]
          have hy12 : y₁ = y₂ := by
            have hl : y₁ = residue 𝒪[M] y'_int := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.yCoord hLHS
              rw [WeierstrassCurve.Affine.Point.yCoord_some] at h1
              have h2 : (redM' (φ.pointMap Q)).yCoord =
                  (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
                    (φ.pointMap Q)).yCoord :=
                yCoord_cast_eq hred' _
              rw [← h1, h2, ← hred_coords.2]
              exact congrArg (residue 𝒪[M]) (Subtype.ext hy'_val.symm)
            rw [hl, hy'_res, hRHS, WeierstrassCurve.Affine.Point.yCoord_some]
          subst hx12; subst hy12; rfl




/-- Transport of a morphism along an equality of source curves. -/
theorem exists_hom_cast_source {k : Type*} [Field k] [DecidableEq k] {E₁ E₂ X : WeierstrassCurve k}
    [E₁.IsElliptic] [E₂.IsElliptic] [X.IsElliptic] (h : E₁ = E₂) (f : Hom E₂.toAffine X.toAffine) :
    ∃ g : Hom E₁.toAffine X.toAffine, ∀ P, g.pointMap P =
      f.pointMap (AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h P) := by
  subst h; exact ⟨f, fun P ↦ rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Reduction of a prime-to-`p` isogeny between two curves with good reduction**, with point
compatibility. Let `ψ : W → W'` be an isogeny of degree `N` over a local field `K`, both curves
minimal with good reduction, `N` prime to the residue characteristic. Over an unramified tower
`K ⊆ L ⊆ L'` there is a morphism `ψ_res` of the reductions such that for every point `Q` whose
reduction does not lie in the reduced kernel `Φ_res`, the reduction of `ψ Q` is `ψ_res` of the
reduction of `Q`. The reduced kernel is the reduction of `ker ψ` (`ψ_res` is the reduced Vélu
isogeny followed by the reduced variable change). -/
theorem exists_reduced_isogeny.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    [IsMinimal 𝒪[K] W'] [(integralModel 𝒪[K] W').IsElliptic]
    {N : ℕ} (hNk : (N : 𝓀[K]) ≠ 0)
    (ψ : Isogeny W.toAffine W'.toAffine) (hdeg : ψ.degree = N) :
    ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L)
      (_ : IsUnramified K L) (_ : DecidableEq L) (_ : DecidableEq 𝓀[L])
      (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : ((W⁄L)⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] ((W⁄L)⁄L'))
      (_ : (integralModel 𝒪[L'] ((W⁄L)⁄L')).IsElliptic)
      (_ : ((W'⁄L)⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] ((W'⁄L)⁄L'))
      (_ : (integralModel 𝒪[L'] ((W'⁄L)⁄L')).IsElliptic)
      (_ : (((W⁄L)⁄L').reduction 𝒪[L']).IsElliptic)
      (_ : (((W'⁄L)⁄L').reduction 𝒪[L']).IsElliptic)
      (ψ' : Hom ((W⁄L)⁄L').toAffine ((W'⁄L)⁄L').toAffine)
      (ψ_res : Hom (((W⁄L)⁄L').reduction 𝒪[L']).toAffine
        (((W'⁄L)⁄L').reduction 𝒪[L']).toAffine),
      ψ' = (Hom.ofIsogeny ψ).map ((algebraMap L L').comp (algebraMap K L)) ∧
      ∀ (Q : ((W⁄L)⁄L').toAffine.Point) (n : ℕ), (n : 𝓀[L']) ≠ 0 → n • Q = 0 →
        WeierstrassCurve.Affine.Point.reductionHom (valuation L') (ψ'.pointMap Q) =
          ψ_res.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation L') Q) := by
  classical
  obtain ⟨L, _, _, _, _, _, _, _, _, _, hWL_ell, hWL_min, hWL_intEll, hW'L_ell, hW'L_min,
    hW'L_intEll, ψL, D, hD, hψL_eq, hfac, hΦ_tor⟩ :=
    exists_velu_over_unramified_isogeny W W' hNk ψ hdeg
  have hNL : (N : 𝓀[L]) ≠ 0 := by
    rwa [← map_natCast (algebraMap 𝓀[K] 𝓀[L]),
      map_ne_zero_iff _ (algebraMap 𝓀[K] 𝓀[L]).injective]
  have hWres_ell : ((W⁄L).reduction 𝒪[L]).IsElliptic := by
    change ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).IsElliptic; infer_instance
  obtain ⟨L', _, _, _, _, _, _, _, _, _, hWL'_ell, hWL'_min, hWL'_intEll, hW'L'_ell, hW'L'_min,
      hW'L'_intEll, Φ_res, hΦ_res_fin, D_int, eΦ', hΦ_res_tor, hD_int_base, hD_res, heΦ'⟩ :=
    exists_reduced_velu_model_isogeny (W⁄L) (W'⁄L) hNL ψL.ker hΦ_tor D hD
  let V : WeierstrassCurve L := WeierstrassCurve.Affine.veluCurve (W⁄L).toAffine ψL.ker
  have hV_ell : V.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve (W⁄L).toAffine ψL.ker
  have hV'_ell : (V⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  let Wres : WeierstrassCurve 𝓀[L] := (W⁄L).reduction 𝒪[L]
  let V_res : WeierstrassCurve 𝓀[L] := WeierstrassCurve.Affine.veluCurve Wres.toAffine Φ_res
  have hVres_ell : V_res.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve Wres.toAffine Φ_res
  have hVres'_ell : (V_res⁄𝓀[L']).IsElliptic := by
    rw [WeierstrassCurve.baseChange]; infer_instance
  have hWL'_red : ((W⁄L)⁄L').reduction 𝒪[L'] = Wres⁄𝓀[L'] :=
    (W⁄L).reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing
  have hWresL'_ell : (Wres⁄𝓀[L']).IsElliptic := by
    rw [WeierstrassCurve.baseChange]; infer_instance
  have hWred_ell : (((W⁄L)⁄L').reduction 𝒪[L']).IsElliptic := by
    change ((integralModel 𝒪[L'] ((W⁄L)⁄L')).map (residue 𝒪[L'])).IsElliptic; infer_instance
  have hW'red_ell : (((W'⁄L)⁄L').reduction 𝒪[L']).IsElliptic := by
    change ((integralModel 𝒪[L'] ((W'⁄L)⁄L')).map (residue 𝒪[L'])).IsElliptic; infer_instance
  let Φ' : AddSubgroup (((W⁄L)⁄L').toAffine⁄L').toAffine.Point :=
    ψL.ker.map (mapAlongSelfHom (W⁄L).toAffine (algebraMap L L'))
  have _ : Finite Φ' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite ψL.ker)).image _)
  let Φ_res' : AddSubgroup ((Wres⁄𝓀[L']).toAffine⁄𝓀[L']).toAffine.Point :=
    Φ_res.map (mapAlongSelfHom Wres.toAffine (algebraMap 𝓀[L] 𝓀[L']))
  have _ : Finite Φ_res' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp hΦ_res_fin).image _)
  let ψ_V : Isogeny ((W⁄L)⁄L').toAffine (V⁄L').toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny (W⁄L).toAffine ψL.ker).map (algebraMap L L')
  let ψ_Vres : Isogeny (Wres⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res).map (algebraMap 𝓀[L] 𝓀[L'])
  have hψV_XY :
      ψ_V.fieldPullback (V⁄L').toAffine.genericX = ((W⁄L)⁄L').toAffine.veluX Φ' ∧
      ψ_V.fieldPullback (V⁄L').toAffine.genericY = ((W⁄L)⁄L').toAffine.veluY Φ' :=
    fieldPullback_map_veluX_veluY (algebraMap L L') (W⁄L).toAffine V.toAffine ψL.ker _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  have hψVres_XY :
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericX =
        (Wres⁄𝓀[L']).toAffine.veluX Φ_res' ∧
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericY =
        (Wres⁄𝓀[L']).toAffine.veluY Φ_res' :=
    fieldPullback_map_veluX_veluY (algebraMap 𝓀[L] 𝓀[L'])
      Wres.toAffine V_res.toAffine Φ_res _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  have hD' : D_int.baseChange L' • (V⁄L').toAffine = ((W'⁄L)⁄L').toAffine := by
    have h1 : D_int.baseChange L' • (V⁄L') = (W'⁄L)⁄L' := by
      rw [hD_int_base, VariableChange.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.baseChange, map_variableChange]
      exact congrArg (WeierstrassCurve.map · (algebraMap L L')) hD
    exact congrArg WeierstrassCurve.toAffine h1
  -- the base-changed isogeny is the base-changed Vélu factorisation
  have heq : (Hom.ofIsogeny ψL).map (algebraMap L L') =
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange L') hD')).comp
        (Hom.ofIsogeny ψ_V) := by
    have hD_map : D.map (algebraMap L L') • V.toAffine.map (algebraMap L L') =
        (W'⁄L).toAffine.map (algebraMap L L') := by
      rw [← VariableChange.baseChange, ← hD_int_base]; exact hD'
    rw [← hfac, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_map,
      Hom.ofIsogeny_map, Hom.ofIsogeny_map,
      map_variableChangeIsogeny (algebraMap L L') D hD hD_map]
    have hvc : Isogeny.variableChangeIsogeny (D.map (algebraMap L L')) hD_map =
        Isogeny.variableChangeIsogeny (D_int.baseChange L') hD' :=
      (Isogeny.variableChangeIsogeny_inj _ _ _ _).2 hD_int_base.symm
    exact congrArg (fun f ↦ (Hom.ofIsogeny f).comp (Hom.ofIsogeny ψ_V)) hvc
  have hψL_map : (Hom.ofIsogeny ψ).map ((algebraMap L L').comp (algebraMap K L)) =
      (Hom.ofIsogeny ψL).map (algebraMap L L') := by
    rw [← Hom.map_map, Hom.ofIsogeny_map, hψL_eq]
    rfl
  let φ_res0 : Hom (Wres⁄𝓀[L']).toAffine (((W'⁄L)⁄L').reduction 𝒪[L']).toAffine :=
    (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.map (residue 𝒪[L'])) hD_res)).comp
      (Hom.ofIsogeny ψ_Vres)
  obtain ⟨ψ_res, hψ_res⟩ := exists_hom_cast_source hWL'_red φ_res0
  have hNL' : (N : 𝓀[L']) ≠ 0 := by
    rwa [← map_natCast (algebraMap 𝓀[L] 𝓀[L']),
      map_ne_zero_iff _ (algebraMap 𝓀[L] 𝓀[L']).injective]
  let ψ'' : Hom ((W⁄L)⁄L').toAffine ((W'⁄L)⁄L').toAffine := (Hom.ofIsogeny ψL).map (algebraMap L L')
  have heq' : ψ'' = (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange L') hD')).comp
      (Hom.ofIsogeny ψ_V) := heq
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, L', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hWL'_ell, hWL'_min, hWL'_intEll, hW'L'_ell, hW'L'_min, hW'L'_intEll,
    hWred_ell, hW'red_ell, ψ'', ψ_res, hψL_map.symm, ?_⟩
  intro Q n hn hnQ
  refine Eq.trans ?_ (hψ_res _).symm
  rw [heq']
  by_cases hQ : WeierstrassCurve.Affine.Point.equivBaseChangeSelf (Wres⁄𝓀[L']).toAffine
      (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point) hWL'_red
        (WeierstrassCurve.Affine.Point.reductionHom (valuation L') Q)) ∈ Φ_res'
  · -- `Q` reduces into the reduced kernel, so it lies in the kernel: both sides vanish
    obtain ⟨R0, hR0⟩ := eΦ'.surjective ⟨_, hQ⟩
    have hR0red := heΦ' R0
    rw [hR0] at hR0red
    simp only at hR0red
    let e := WeierstrassCurve.Affine.Point.equivBaseChangeSelf ((W⁄L)⁄L').toAffine
    let P0 : (((W⁄L)⁄L').toAffine⁄L').toAffine.Point := R0.val
    have hP0mem : P0 ∈ Φ' := R0.property
    have hP0tor : N • P0 = 0 := by
      obtain ⟨R1, hR1, hR1e⟩ := hP0mem
      rw [← hR1e]
      have h := map_nsmul (mapAlongSelfHom (W⁄L).toAffine (algebraMap L L')) N R1
      rw [hΦ_tor ⟨R1, hR1⟩, map_zero] at h
      exact h.symm
    have hNR0 : N • e.symm P0 = 0 := by rw [← map_nsmul, hP0tor, map_zero]
    have hQR : e.symm P0 = Q := by
      have hnN : ((n * N : ℕ) : 𝓀[L']) ≠ 0 := by
        rw [Nat.cast_mul]; exact mul_ne_zero hn hNL'
      refine reductionHom_inj_on_torsion ((W⁄L)⁄L') hnN (P₁ := e.symm P0) (P₂ := Q) ?_ ?_
        ((AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point)
          hWL'_red).injective (by exact hR0red))
      · rw [mul_comm, mul_nsmul, hNR0, nsmul_zero]
      · rw [mul_nsmul, hnQ, nsmul_zero]
    have hψVQ : (Hom.ofIsogeny ψ_V).pointMap Q = 0 := by
      rw [pointMap_velu_eq_zero_iff Φ' ψ_V hψV_XY.1 Q, ← hQR, AddEquiv.apply_symm_apply]
      exact hP0mem
    have hψVresQ : (Hom.ofIsogeny ψ_Vres).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point) hWL'_red
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L') Q)) = 0 :=
      (pointMap_velu_eq_zero_iff Φ_res' ψ_Vres hψVres_XY.1 _).2 hQ
    simp only [φ_res0, Hom.comp_pointMap, hψVQ, hψVresQ, Hom.pointMap_zero, map_zero]
    rfl
  · exact reductionHom_comm_velu_variableChange_isogeny (M := L') (W := (W⁄L)⁄L') (V := V⁄L')
      (W' := (W'⁄L)⁄L') (Wres := Wres⁄𝓀[L']) (Vres := V_res⁄𝓀[L'])
      (W'res := ((W'⁄L)⁄L').reduction 𝒪[L']) hWL'_red rfl Φ' Φ_res' eΦ' heΦ' ψ_V hψV_XY.1
      hψV_XY.2 ψ_Vres hψVres_XY.1 hψVres_XY.2 D_int hD' hD_res Q hQ


end VasiuICM.PaperLibVelu
