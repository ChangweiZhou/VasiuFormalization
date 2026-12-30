import RequestProject.Bridge.PaperLibVeluIsogeny
import RequestProject.Bridge.TauCetiGoodReduction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The reduced CM action at a good place, with the right differential coefficient

Over a nonarchimedean local field `K`, let `W` be an elliptic curve that has good reduction after
a change of variables `C`, and `φ` an endomorphism with `φ² − bφ + c = 0`, `b² − 4c < 0`. When
`2`, `b` and `c` are units mod `p`, the reduction `ψ_res` of `φ` (over an unramified tower)
satisfies the same relation, is compatible with reduction on prime-to-`p` torsion, and acts on
the invariant differential by the residue of the image of `diffCoeff φ` (so the CM prime `𝔭` is
not swapped with `𝔭̄`).
-/

set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.VeluPointMap

namespace VasiuICM.CMReducedLocal

open VasiuICM.TauCetiBridge (diffCoeff diffCoeffRingHom diffCoeff_eq_of_pullbackDifferential
  pullbackDifferential_eq_diffCoeff_smul)

section Field

variable {F : Type*} [Field F]

/-- The differential coefficient of an endomorphism satisfies its quadratic relation. -/
theorem diffCoeff_quadratic {W : WeierstrassCurve.Affine F} [W.IsElliptic] {b c : ℤ}
    {φ : Hom W W} (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    diffCoeff φ ^ 2 - b * diffCoeff φ + c = 0 := by
  have h := congrArg (diffCoeffRingHom (W := W)) hφ
  rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero] at h
  simp only [zsmul_eq_mul, mul_one] at h
  exact h

/-- The differential coefficient commutes with base change of the field. -/
theorem diffCoeff_map {K : Type*} [Field K] (f : F →+* K) {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] (φ : Hom W W) : diffCoeff (φ.map f) = f (diffCoeff φ) := by
  rcases Hom.eq_zero_or_exists_ofIsogeny φ with rfl | ⟨ψ, rfl⟩
  · rw [Hom.zero_map, show diffCoeff (0 : Hom (W.map f) (W.map f)) = 0 from
      map_zero (diffCoeffRingHom (W := W.map f)), show diffCoeff (0 : Hom W W) = 0 from
      map_zero (diffCoeffRingHom (W := W)), map_zero]
  · apply diffCoeff_eq_of_pullbackDifferential
    rw [Hom.ofIsogeny_map, Hom.pullbackDifferential_ofIsogeny]
    have h := pullbackDifferential_eq_diffCoeff_smul (Hom.ofIsogeny ψ)
    rw [Hom.pullbackDifferential_ofIsogeny] at h
    exact Isogeny.map_pullbackDifferential_invariantDifferential_eq_smul ψ f h

variable {W W' : WeierstrassCurve.Affine F} [W.IsElliptic] [W'.IsElliptic]
  (C : VariableChange F) (h : C • W = W') (h' : C⁻¹ • W' = W)

/-- The two variable-change morphisms. -/
noncomputable abbrev vcA : Hom W W' := Hom.ofIsogeny (Isogeny.variableChangeIsogeny C h)
/-- The inverse variable-change morphism. -/
noncomputable abbrev vcB : Hom W' W := Hom.ofIsogeny (Isogeny.variableChangeIsogeny C⁻¹ h')

theorem vcB_comp_vcA : (vcB C h').comp (vcA C h) = Hom.id W := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.variableChangeIsogeny_inv_comp]; rfl

theorem vcA_comp_vcB : (vcA C h).comp (vcB C h') = Hom.id W' := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.variableChangeIsogeny_comp]
  have h1 : C * C⁻¹ = 1 := mul_inv_cancel C
  have := Isogeny.variableChangeIsogeny_one (W₁ := W') (one_smul _ W')
  rw [← (Isogeny.variableChangeIsogeny_inj (C * C⁻¹) 1 (by rw [mul_smul, h', h]) (one_smul _ W')).2 h1]
    at this
  rw [this]; rfl

theorem vcB_comp_vcA_comp {W₀ : WeierstrassCurve.Affine F} (X : Hom W₀ W) :
    (vcB C h').comp ((vcA C h).comp X) = X := by
  rw [← Hom.comp_assoc, vcB_comp_vcA, Hom.id_comp]

/-- **Conjugation by a change of variables**, as a ring homomorphism `End W →+* End W'`. -/
noncomputable def conjVC : Hom W W →+* Hom W' W' where
  toFun φ := (vcA C h).comp (φ.comp (vcB C h'))
  map_one' := by rw [Hom.one_def, Hom.id_comp, vcA_comp_vcB]; rfl
  map_mul' φ ψ := by
    simp only [Hom.mul_def, Hom.comp_assoc, vcB_comp_vcA_comp]
  map_zero' := by rw [Hom.zero_comp, Hom.comp_zero]
  map_add' φ ψ := by rw [Hom.add_comp, Hom.comp_add]

theorem conjVC_apply (φ : Hom W W) :
    conjVC C h h' φ = (vcA C h).comp (φ.comp (vcB C h')) := rfl

/-- Conjugation does not change the differential coefficient. -/
theorem diffCoeff_conjVC (φ : Hom W W) : diffCoeff (conjVC C h h' φ) = diffCoeff φ := by
  apply diffCoeff_eq_of_pullbackDifferential
  rw [conjVC_apply, Hom.pullbackDifferential_comp, Hom.pullbackDifferential_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, vcA, vcB,
    Hom.pullbackDifferential_ofIsogeny (Isogeny.variableChangeIsogeny C h),
    Hom.pullbackDifferential_ofIsogeny (Isogeny.variableChangeIsogeny C⁻¹ h'),
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential C h,
    LinearMap.map_smul, pullbackDifferential_eq_diffCoeff_smul, LinearMap.map_smul,
    LinearMap.map_smul,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential C⁻¹ h', smul_smul,
    smul_smul]
  congr 1
  have hu : ((C⁻¹).u : F) * C.u = 1 := by
    change ((C.u⁻¹ : Fˣ) : F) * C.u = 1
    simp
  linear_combination diffCoeff φ * hu

theorem conjVC_quadratic {b c : ℤ} {φ : Hom W W} (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    conjVC C h h' φ ^ 2 - b • conjVC C h h' φ + c • 1 = 0 := by
  have := congrArg (conjVC C h h') hφ
  rwa [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero] at this

end Field

section Local

/-- Good reduction makes the integral model elliptic. -/
theorem isElliptic_integralModel_of_hasGoodReduction {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [hg : W.HasGoodReduction 𝒪[K]] :
    (integralModel 𝒪[K] W).IsElliptic := by
  have hred : (W.reduction 𝒪[K]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction 𝒪[K]).1 hg
  have hu : IsUnit ((integralModel 𝒪[K] W).map (residue 𝒪[K])).Δ := hred.isUnit
  rw [map_Δ] at hu
  exact ⟨(IsLocalRing.residue_ne_zero_iff_isUnit _).1 hu.ne_zero⟩

set_option maxHeartbeats 1600000 in
/-- **The reduced CM endomorphism at a good place, with its differential coefficient.** -/
theorem exists_reduced_endomorphism_diffCoeff.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) [hg : (C • W).HasGoodReduction 𝒪[K]]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) (hNk : (c.natAbs : 𝓀[K]) ≠ 0)
    (h2k : (2 : 𝓀[K]) ≠ 0) (hbk : (b : 𝓀[K]) ≠ 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L)
      (_ : IsUnramified K L) (_ : DecidableEq L) (_ : DecidableEq 𝓀[L])
      (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : (((C • W)⁄L)⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (((C • W)⁄L)⁄L'))
      (_ : (integralModel 𝒪[L'] (((C • W)⁄L)⁄L')).IsElliptic)
      (_ : (((C • W)⁄L)⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (((C • W)⁄L)⁄L'))
      (_ : (integralModel 𝒪[L'] (((C • W)⁄L)⁄L')).IsElliptic)
      (_ : ((((C • W)⁄L)⁄L').reduction 𝒪[L']).IsElliptic)
      (_ : ((((C • W)⁄L)⁄L').reduction 𝒪[L']).IsElliptic)
      (ψ' : Hom (((C • W)⁄L)⁄L').toAffine (((C • W)⁄L)⁄L').toAffine)
      (ψ_res : Hom ((((C • W)⁄L)⁄L').reduction 𝒪[L']).toAffine
        ((((C • W)⁄L)⁄L').reduction 𝒪[L']).toAffine),
      ψ' = (conjVC C (W := W.toAffine) (W' := (C • W).toAffine) rfl (inv_smul_smul C W) φ).map
        ((algebraMap L L').comp (algebraMap K L)) ∧
      ψ_res ^ 2 - b • ψ_res + c • 1 = 0 ∧
      (∀ (Q : (((C • W)⁄L)⁄L').toAffine.Point) (n : ℕ), (n : 𝓀[L']) ≠ 0 → n • Q = 0 →
        WeierstrassCurve.Affine.Point.reductionHom (valuation L') (ψ'.pointMap Q) =
          ψ_res.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation L') Q)) ∧
      ∃ a : 𝒪[L'], (a : L') = algebraMap L L' (algebraMap K L (diffCoeff φ)) ∧
        diffCoeff ψ_res = IsLocalRing.residue 𝒪[L'] a := by
  classical
  have := isElliptic_integralModel_of_hasGoodReduction (C • W)
  set φ₀ := conjVC C (W := W.toAffine) (W' := (C • W).toAffine) rfl (inv_smul_smul C W) φ
  have hφ₀ : φ₀ ^ 2 - b • φ₀ + c • 1 = 0 := conjVC_quadratic _ _ _ hφ
  obtain ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, L', j1, j2, j3, j4, j5, j6, j7, j8, j9,
      k1, k2, k3, k4, k5, k6, k7, k8, ψ', ψ_res, hψ', hquad, htor, u, hu, hsq1, hsq2⟩ :=
    VasiuICM.PaperLibVelu.exists_reduced_endomorphism_compat (C • W) hdisc hNk h2k φ₀ hφ₀
  have hdc : diffCoeff ψ' = algebraMap L L' (algebraMap K L (diffCoeff φ)) := by
    rw [hψ']
    refine (diffCoeff_map ((algebraMap L L').comp (algebraMap K L)) φ₀).trans ?_
    rw [diffCoeff_conjVC]; rfl
  have hqa := diffCoeff_quadratic (map_quadratic_relation hφ₀ ((algebraMap L L').comp
    (algebraMap K L)))
  rw [← hψ'] at hqa
  have hqr := diffCoeff_quadratic hquad
  have h2L' : (2 : 𝓀[L']) ≠ 0 := by
    rw [← map_ofNat (algebraMap 𝓀[L] 𝓀[L']) 2, ← map_ofNat (algebraMap 𝓀[K] 𝓀[L]) 2]
    exact (map_ne_zero_iff _ (algebraMap 𝓀[L] 𝓀[L']).injective).2
      ((map_ne_zero_iff _ (algebraMap 𝓀[K] 𝓀[L]).injective).2 h2k)
  have hbL' : (b : 𝓀[L']) ≠ 0 := by
    rw [← map_intCast (algebraMap 𝓀[L] 𝓀[L']) b, ← map_intCast (algebraMap 𝓀[K] 𝓀[L]) b]
    exact (map_ne_zero_iff _ (algebraMap 𝓀[L] 𝓀[L']).injective).2
      ((map_ne_zero_iff _ (algebraMap 𝓀[K] 𝓀[L]).injective).2 hbk)
  obtain ⟨a, ha, hr⟩ :=
    VasiuICM.PaperLibVelu.exists_integral_root_residue hu hsq1 hsq2 hqa hqr h2L' hbL'
  exact ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, L', j1, j2, j3, j4, j5, j6, j7, j8, j9,
    k1, k2, k3, k4, k5, k6, k7, k8, ψ', ψ_res, hψ', hquad, htor, a, ha.trans hdc, hr⟩

end Local

section NumberField

open IsDedekindDomain NumberField

set_option maxHeartbeats 1600000 in
/-- **The reduced CM endomorphism at a good prime of a number field.** For `v` a finite place of
`F` at which `W` has good reduction after a change of variables `C` over `F_v`, and `2`, `b`, `c`
units mod `v`, the reduction of `φ` over an unramified tower of `F_v` satisfies the same
quadratic relation, is compatible with reduction on prime-to-`p` torsion, and acts on the
invariant differential by the residue of the image of `diffCoeff φ ∈ F`. -/
theorem exists_reduced_endomorphism_diffCoeff_numberField
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 F)) (C : VariableChange (v.adicCompletion F))
    [hg : (C • W.baseChange (v.adicCompletion F)).HasGoodReduction 𝒪[v.adicCompletion F]]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) (hNk : (c.natAbs : 𝓀[v.adicCompletion F]) ≠ 0)
    (h2k : (2 : 𝓀[v.adicCompletion F]) ≠ 0) (hbk : (b : 𝓀[v.adicCompletion F]) ≠ 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    haveI : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra (v.adicCompletion F) L)
      (_ : ValuativeExtension (v.adicCompletion F) L)
      (_ : IsUnramified (v.adicCompletion F) L) (_ : DecidableEq L) (_ : DecidableEq 𝓀[L])
      (L' : Type) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : ((((C • W.baseChange (v.adicCompletion F))⁄L)⁄L').reduction 𝒪[L']).IsElliptic)
      (ψ_res : Hom ((((C • W.baseChange (v.adicCompletion F))⁄L)⁄L').reduction 𝒪[L']).toAffine
        ((((C • W.baseChange (v.adicCompletion F))⁄L)⁄L').reduction 𝒪[L']).toAffine),
      ψ_res ^ 2 - b • ψ_res + c • 1 = 0 ∧
      ∃ a : 𝒪[L'], (a : L') =
          algebraMap L L' (algebraMap (v.adicCompletion F) L (algebraMap F _ (diffCoeff φ))) ∧
        diffCoeff ψ_res = IsLocalRing.residue 𝒪[L'] a := by
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, L', j1, j2, j3, j4, j5, j6, j7, j8, j9,
      k1, k2, k3, k4, k5, k6, k7, k8, ψ', ψ_res, -, hquad, -, a, ha, hr⟩ :=
    exists_reduced_endomorphism_diffCoeff (W.baseChange (v.adicCompletion F)) C hdisc hNk h2k hbk
      (φ.map (algebraMap F (v.adicCompletion F)))
      (map_quadratic_relation hφ (algebraMap F (v.adicCompletion F)))
  refine ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, L', j1, j2, j3, j4, j5, j6, j7, j8, j9,
    k7, ψ_res, hquad, a, ?_, hr⟩
  rw [ha]
  exact congrArg (fun x ↦ algebraMap L L' (algebraMap (v.adicCompletion F) L x))
    (diffCoeff_map (algebraMap F (v.adicCompletion F)) φ)

end NumberField

end VasiuICM.CMReducedLocal
