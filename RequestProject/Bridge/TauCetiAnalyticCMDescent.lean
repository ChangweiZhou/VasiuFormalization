import RequestProject.Bridge.TauCetiAnalyticCMAlgebraic
import RequestProject.Bridge.TauCetiIsogenyY
import RequestProject.Bridge.TauCetiDifferentialCoeff
import RequestProject.Bridge.TauCetiTorsionAlgebraic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GeneratedByY

/-!
# The analytic CM endomorphisms are defined over an algebraically closed subfield of `ℂ`

Let `A ⊆ ℂ` be a subfield containing `g₂, g₃` of the period pair `L` and every complex number
integral over `A` (for example the algebraic numbers). For a multiplier `a` of `Λ`, the scalar
isogeny `z ↦ a z` of `E_Λ` descends uniquely to the curve `latticeCurveOver L A` over `A`:

* `x ∘ [a]` is a quotient of polynomials over `A` (`exists_xRatFunc_model`), since the torsion
  values of `℘` are integral over `A`;
* the differential constant `c` of `[a]` is an algebraic integer, being the image of the
  algebraic integer `a` under a ring homomorphism, hence lies in `A`;
* `y ∘ [a] = R(x) · y / c` with `R` over `A` (`fieldPullback_genericY_eq`).

This is step (i-b4) of CM-4e in the CM main theorem plan.
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge.AnalyticCM

variable {L : PeriodPair}

/-- A ring homomorphism commutes with `aeval` after mapping the coefficients. -/
theorem map_aeval_eq {A B C D : Type*} [Field A] [Field B] [Field C] [Field D] [Algebra A C]
    [Algebra B D] (f : A →+* B) (g : C →+* D) (hfg : g.comp (algebraMap A C) = (algebraMap B D).comp f)
    (x : C) (p : A[X]) : g (aeval x p) = aeval (g x) (p.map f) := by
  rw [aeval_def, aeval_def, hom_eval₂, hfg, eval₂_map]

/-- **The differential constant of an analytic CM endomorphism is an algebraic integer.** -/
theorem isIntegral_diffCoeff_analyticEnd (α : L.lattice.leftOrder) :
    IsIntegral ℤ (diffCoeff (analyticEnd L α)) := by
  have hα := PeriodPair.isIntegral_of_mem_leftOrder_lattice α.property
  have hα' : IsIntegral ℤ α :=
    (isIntegral_algHom_iff L.lattice.leftOrder.val Subtype.val_injective).mp hα
  have := hα'.map ((diffCoeffRingHom (W := L.weierstrassCurve.toAffine)).comp
    (analyticEndRingHom L)).toIntAlgHom
  exact this

theorem analyticEnd_mk (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice) :
    analyticEnd L ⟨(a : ℂ), Submodule.mem_leftOrder_iff.mpr h⟩ =
      Isogeny.Hom.ofIsogeny (scalarIsogeny a h) := by
  have hcongr : ∀ (b c : ℂˣ) (hb : ∀ z ∈ L.lattice, (b : ℂ) * z ∈ L.lattice)
      (hc : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L.lattice), b = c →
      scalarIsogeny b hb = scalarIsogeny c hc := by
    rintro b c hb hc rfl; rfl
  unfold analyticEnd
  rw [dif_neg a.ne_zero]
  exact congrArg _ (hcongr _ _ _ _ (Units.mk0_val a _))

/-- **Descent of an analytic CM endomorphism to a subfield `B` over which its `x`-coordinate and
its differential constant are defined.** -/
theorem existsUnique_descent_of_model (A : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ A)
    (h3 : L.g₃ ∈ A) (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice) (N' D' : A[X])
    (hD'0 : D' ≠ 0)
    (hND : N'.map (algebraMap A ℂ) * (scalarIsogeny a h).xRatFunc.denom =
      (scalarIsogeny a h).xRatFunc.num * D'.map (algebraMap A ℂ))
    (hcA : diffCoeff (Isogeny.Hom.ofIsogeny (scalarIsogeny a h)) ∈ A) :
    ∃! ψ : Isogeny (latticeCurveOver L A h2 h3).toAffine (latticeCurveOver L A h2 h3).toAffine,
      ψ.map (algebraMap A ℂ) = scalarIsogeny a h := by
  classical
  have hD'ℂ : D'.map (algebraMap A ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap A ℂ).injective).mpr hD'0
  have hu : (scalarIsogeny a h).fieldPullback (genericX L.weierstrassCurve.toAffine) =
      aeval (genericX L.weierstrassCurve.toAffine) (N'.map (algebraMap A ℂ)) /
        aeval (genericX L.weierstrassCurve.toAffine) (D'.map (algebraMap A ℂ)) := by
    rw [fieldPullback_genericX_eq_aeval_div, div_eq_div_iff
      (aeval_genericX_ne_zero (RatFunc.denom_ne_zero _)) (aeval_genericX_ne_zero hD'ℂ),
      ← map_mul, ← map_mul, hND, mul_comm]
  -- the differential constant lies in `A`
  set c := diffCoeff (Isogeny.Hom.ofIsogeny (scalarIsogeny a h))
  have hc : (scalarIsogeny a h).pullbackDifferential
      (invariantDifferential L.weierstrassCurve.toAffine) =
        c • invariantDifferential L.weierstrassCurve.toAffine := by
    rw [← Isogeny.Hom.pullbackDifferential_ofIsogeny]
    exact pullbackDifferential_eq_diffCoeff_smul _
  have hc0 : c ≠ 0 := Isogeny.ne_zero_of_pullbackDifferential_eq_smul _ hc
  have hv := fieldPullback_genericY_eq (W := L.weierstrassCurve.toAffine)
    (by simp) (by simp)
    (scalarIsogeny a h) hD'ℂ hu hc0 hc
  set W₀ := latticeCurveOver L A h2 h3
  have hfg := FunctionField.map_comp_algebraMap W₀.toAffine (algebraMap A ℂ)
  let mp : W₀.toAffine.FunctionField →+* L.weierstrassCurve.toAffine.FunctionField :=
    FunctionField.map W₀.toAffine (algebraMap A ℂ)
  let g : W₀.toAffine.FunctionField →+* L.weierstrassCurve.toAffine.FunctionField :=
    (scalarIsogeny a h).fieldPullback.toRingHom.comp mp
  have hmapx : mp (genericX W₀.toAffine) = genericX L.weierstrassCurve.toAffine :=
    FunctionField.map_genericX _ _
  have hmapy : mp (genericY W₀.toAffine) = genericY L.weierstrassCurve.toAffine :=
    FunctionField.map_genericY _ _
  let S : Subfield W₀.toAffine.FunctionField := (mp.fieldRange).comap g
  have hmp : ∀ p : A[X], mp (aeval (genericX W₀.toAffine) p) =
      aeval (genericX L.weierstrassCurve.toAffine) (p.map (algebraMap A ℂ)) := fun p ↦ by
    rw [← hmapx]; exact map_aeval_eq _ _ hfg _ p
  have hmpc : mp (algebraMap A W₀.toAffine.FunctionField ⟨c, hcA⟩) =
      algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField c :=
    FunctionField.map_algebraMap _ _ _
  have hconst : ∀ r : A, algebraMap A W₀.toAffine.FunctionField r ∈ S := by
    intro r
    have hm : mp (algebraMap A W₀.toAffine.FunctionField r) =
        algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField (r : ℂ) :=
      FunctionField.map_algebraMap _ _ r
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨algebraMap A W₀.toAffine.FunctionField r, ?_⟩
    rw [RingHom.comp_apply, hm]
    exact ((scalarIsogeny a h).fieldPullback.commutes (r : ℂ)).symm
  have hx : genericX W₀.toAffine ∈ S := by
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨aeval (genericX W₀.toAffine) N' / aeval (genericX W₀.toAffine) D', ?_⟩
    rw [RingHom.comp_apply, hmapx]
    erw [hu]
    rw [map_div₀, hmp, hmp]
  have hy : genericY W₀.toAffine ∈ S := by
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨aeval (genericX W₀.toAffine) (derivative N' * D' - N' * derivative D') /
      aeval (genericX W₀.toAffine) D' ^ 2 * genericY W₀.toAffine /
        algebraMap A W₀.toAffine.FunctionField ⟨c, hcA⟩, ?_⟩
    rw [RingHom.comp_apply, hmapy]
    erw [hv]
    rw [map_div₀, map_mul, map_div₀, map_pow, hmp, hmp, hmapy, hmpc, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.derivative_map, Polynomial.derivative_map]
  have htop : ∀ z, z ∈ S := by
    intro z
    have hz : z ∈ (IntermediateField.adjoin A
        {genericX W₀.toAffine, genericY W₀.toAffine}).toSubfield := by
      rw [adjoin_genericX_genericY_eq_top]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hz
    refine (Subfield.closure_le.mpr ?_) hz
    rintro w (⟨r, rfl⟩ | hw)
    · exact hconst r
    · rcases hw with rfl | rfl
      · exact hx
      · exact hy
  refine Isogeny.existsUnique_map_eq_of_fieldPullback_mem_range W₀ W₀ (K := ℂ)
    (scalarIsogeny a h) fun z ↦ ?_
  exact htop z

/-- **Descent of an analytic CM endomorphism to `A`.** -/
theorem existsUnique_descent_scalarIsogeny (A : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ A)
    (h3 : L.g₃ ∈ A) (hAc : ∀ z : ℂ, IsIntegral A z → z ∈ A)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice) :
    ∃! ψ : Isogeny (latticeCurveOver L A h2 h3).toAffine (latticeCurveOver L A h2 h3).toAffine,
      ψ.map (algebraMap A ℂ) = scalarIsogeny a h := by
  have hA : ∀ z : ℂ, z ∉ L.lattice → (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ L.lattice) →
      L.weierstrassP z ∈ A := by
    rintro z hz ⟨N, hN, hNz⟩
    exact hAc _ (isIntegral_weierstrassP_of_torsion L A h2 h3 hN hNz hz).1
  obtain ⟨N', D', hD'0, hND⟩ := exists_xRatFunc_model A hA a h
  have hcint : IsIntegral ℤ (diffCoeff (Isogeny.Hom.ofIsogeny (scalarIsogeny a h))) := by
    have := isIntegral_diffCoeff_analyticEnd (L := L) ⟨(a : ℂ), Submodule.mem_leftOrder_iff.mpr h⟩
    rwa [analyticEnd_mk] at this
  exact existsUnique_descent_of_model A h2 h3 a h N' D' hD'0 hND (hAc _ hcint.tower_top)

end VasiuICM.TauCetiBridge.AnalyticCM
