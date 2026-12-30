import RequestProject.Bridge.TauCetiAnalyticIsogenyDescent

/-!
# The scalar isogeny `z ↦ a z` pulls the invariant differential back to `a ω`

For period pairs `L, L'` and `a ∈ ℂˣ` with `a Λ ⊆ Λ'`, the scalar isogeny `E_Λ → E_Λ'` satisfies
`φ^* ω' = a ω`. Write `x ∘ φ = R(x)` with `R = N / D`. Then `℘'(a z) / 2 = R'(℘ z) (℘'(z) / 2) / c`
(the `y`-coordinate formula), while differentiating `℘(a z) = R(℘ z)` gives
`a ℘'(a z) = R'(℘ z) ℘'(z)`. At a point with `℘'(a z) ≠ 0` this forces `c = a`.

This is premise (H1) of the CM main theorem at one Frobenius.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine PeriodPair
  Filter Topology

open scoped OnePoint
open TauCeti.RiemannSurface

namespace VasiuICM.TauCetiBridge.ScalarDiffCoeff

open AnalyticCM

variable {L L' : PeriodPair}

theorem aeval_functionFieldEquiv (P : ℂ[X]) :
    L.functionFieldEquiv (aeval L.weierstrassCurve.toAffine.genericX P) =
      aeval L.weierstrassPMeromorphicFunction P := by
  rw [← functionFieldEquiv_genericX]
  exact (Polynomial.aeval_algHom_apply L.functionFieldEquiv.toAlgHom _ P).symm

/-- **The scalar isogeny pulls `ω'` back to `a ω`.** -/
theorem pullbackDifferential_scalarIsogeny (a : ℂˣ)
    (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    (scalarIsogeny a h).pullbackDifferential (invariantDifferential L'.weierstrassCurve.toAffine) =
      (a : ℂ) • invariantDifferential L.weierstrassCurve.toAffine := by
  classical
  obtain ⟨c, hc, -⟩ :=
    (scalarIsogeny a h).existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  suffices hca : c = a by rw [← hca]; exact hc
  have hc0 : c ≠ 0 := Isogeny.ne_zero_of_pullbackDifferential_eq_smul _ hc
  set N := (scalarIsogeny a h).xRatFunc.num with hNdef
  set D := (scalarIsogeny a h).xRatFunc.denom with hDdef
  have hD : D ≠ 0 := RatFunc.denom_ne_zero _
  have hv := fieldPullback_genericY_eq₂ (W := L.weierstrassCurve.toAffine)
    (W' := L'.weierstrassCurve.toAffine) (by simp) (by simp) (by simp) (by simp)
    (scalarIsogeny a h) hD (fieldPullback_genericX_eq_aeval_div _) hc0 hc
  rw [fieldPullback_scalarIsogeny] at hv
  have hm := congrArg L.functionFieldEquiv hv
  rw [functionFieldEquiv_scalarFunctionFieldHom_genericY, map_div₀, map_mul, map_div₀,
    map_pow, aeval_functionFieldEquiv, aeval_functionFieldEquiv, functionFieldEquiv_genericY,
    AlgEquiv.commutes] at hm
  -- the three meromorphic functions to avoid
  set P := L.weierstrassPMeromorphicFunction
  set G := (L'.isEllipticFunction_derivWeierstrassP.comp_mul (a : ℂ) h).toMeromorphicFunction
  have hDP0 : aeval P D ≠ 0 := by
    rw [← aeval_functionFieldEquiv]
    exact (map_ne_zero_iff _ L.functionFieldEquiv.injective).2 (aeval_genericX_ne_zero hD)
  have hG0 : G ≠ 0 := by
    intro hG
    have h2 : L.functionFieldEquiv (scalarFunctionFieldHom a h
        L'.weierstrassCurve.toAffine.genericY) = G / 2 :=
      functionFieldEquiv_scalarFunctionFieldHom_genericY a h
    rw [hG, zero_div, map_eq_zero_iff _ L.functionFieldEquiv.injective,
      map_eq_zero_iff (scalarFunctionFieldHom a h) (scalarFunctionFieldHom a h).toRingHom.injective] at h2
    exact genericY_ne_zero _ h2
  set S := {x | P x = ∞} ∪ {x | aeval P D x = ((0 : ℂ) : OnePoint ℂ)} ∪
    {x | G x = ((0 : ℂ) : OnePoint ℂ)}
  have hS : S.Finite := ((P.finite_setOf_eq_infty).union
    (MeromorphicFunction.finite_setOf_eq_zero hDP0)).union (MeromorphicFunction.finite_setOf_eq_zero hG0)
  have hinj : Function.Injective fun n : ℕ ↦
      Quotient.mk (AddAction.orbitRel L.lattice ℂ) (testPoint L n) := by
    intro n m hnm
    apply weierstrassP_testPoint_injective (L := L)
    have := congrArg P hnm
    simp only [P] at this
    rw [L.weierstrassPMeromorphicFunction_apply_mk (testPoint_notMem n),
      L.weierstrassPMeromorphicFunction_apply_mk (testPoint_notMem m)] at this
    exact OnePoint.coe_injective this
  obtain ⟨_, ⟨n, rfl⟩, hnS⟩ := ((Set.infinite_range_of_injective hinj).diff hS).nonempty
  set z0 := testPoint L n
  have hz0 : z0 ∉ L.lattice := testPoint_notMem n
  have hPz : P (Quotient.mk (AddAction.orbitRel L.lattice ℂ) z0) = ((L.weierstrassP z0 : ℂ) : OnePoint ℂ) :=
    L.weierstrassPMeromorphicFunction_apply_mk hz0
  have hDz : D.eval (L.weierstrassP z0) ≠ 0 := by
    intro h0
    apply hnS
    refine Or.inl (Or.inr ?_)
    show aeval P D _ = _
    rw [MeromorphicFunction.aeval_apply_of_eq_coe hPz, h0]
  obtain ⟨haz, hxz⟩ := weierstrassP_mul_eq_div₂ a h hz0 hDz
  have hGz : G (Quotient.mk (AddAction.orbitRel L.lattice ℂ) z0) = ((L'.derivWeierstrassP ((a : ℂ) * z0) : ℂ) :
      OnePoint ℂ) :=
    IsEllipticFunction.toMeromorphicFunction_apply_mk _
      ((L'.analyticOnNhd_derivWeierstrassP _ haz).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt)
  have hG' : L'.derivWeierstrassP ((a : ℂ) * z0) ≠ 0 := by
    intro h0; apply hnS; refine Or.inr ?_; show G _ = _; rw [hGz, h0]
  -- evaluate `hm` at `z0`
  have hE1 := congrArg (fun f ↦ f (Quotient.mk (AddAction.orbitRel L.lattice ℂ) z0)) hm
  have h2 : (2 : MeromorphicFunction (AddAction.orbitRel.Quotient L.lattice ℂ))
      (Quotient.mk (AddAction.orbitRel L.lattice ℂ) z0) = ((2 : ℂ) : OnePoint ℂ) := by
    rw [← map_ofNat (algebraMap ℂ (MeromorphicFunction _)) 2,
      MeromorphicFunction.coe_algebraMap]
  rw [MeromorphicFunction.div_apply_of_eq_coe hGz h2 two_ne_zero,
    MeromorphicFunction.div_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.div_apply_of_eq_coe (MeromorphicFunction.aeval_apply_of_eq_coe hPz _)
        (MeromorphicFunction.pow_apply_of_eq_coe (MeromorphicFunction.aeval_apply_of_eq_coe hPz _) 2)
        (pow_ne_zero 2 hDz))
      (L.derivWeierstrassPMeromorphicFunction_div_two_apply_mk hz0))
      (by rw [MeromorphicFunction.coe_algebraMap]) hc0] at hE1
  have hE1' := OnePoint.coe_injective hE1
  -- differentiate `℘(a w) = R(℘ w)` at `z0`
  have hev : (fun w ↦ L'.weierstrassP ((a : ℂ) * w)) =ᶠ[𝓝 z0]
      fun w ↦ N.eval (L.weierstrassP w) / D.eval (L.weierstrassP w) := by
    have h1 : ∀ᶠ w in 𝓝 z0, w ∉ L.lattice :=
      L.isClosed_lattice.isOpen_compl.mem_nhds hz0
    have h2' : ∀ᶠ w in 𝓝 z0, D.eval (L.weierstrassP w) ≠ 0 :=
      ((D.continuous.continuousAt).comp
        (L.analyticOnNhd_weierstrassP z0 hz0).continuousAt).eventually_ne hDz
    filter_upwards [h1, h2'] with w hw1 hw2
    exact (weierstrassP_mul_eq_div₂ a h hw1 hw2).2
  have hdf : HasDerivAt (fun w ↦ L'.weierstrassP ((a : ℂ) * w))
      (L'.derivWeierstrassP ((a : ℂ) * z0) * ((a : ℂ) * 1)) z0 :=
    (hasDerivAt_weierstrassP (L := L') haz).comp z0 ((hasDerivAt_id z0).const_mul (a : ℂ))
  have hP' := hasDerivAt_weierstrassP (L := L) hz0
  have hdg : HasDerivAt (fun w ↦ N.eval (L.weierstrassP w) / D.eval (L.weierstrassP w))
      (((derivative N).eval (L.weierstrassP z0) * L.derivWeierstrassP z0 *
          D.eval (L.weierstrassP z0) -
        N.eval (L.weierstrassP z0) * ((derivative D).eval (L.weierstrassP z0) *
          L.derivWeierstrassP z0)) / D.eval (L.weierstrassP z0) ^ 2) z0 :=
    ((N.hasDerivAt _).comp z0 hP').div ((D.hasDerivAt _).comp z0 hP') hDz
  have hE2 := hdf.unique (hdg.congr_of_eventuallyEq hev)
  simp only [eval_sub, eval_mul] at hE1'
  set u := L'.derivWeierstrassP ((a : ℂ) * z0)
  rw [mul_one] at hE2
  have hkey : u / 2 = u * (a : ℂ) / 2 / c := by
    rw [hE2]
    convert hE1' using 1
    field_simp
    ring
  have : u * c = u * a := by
    rw [eq_div_iff hc0] at hkey
    linear_combination 2 * hkey
  exact mul_left_cancel₀ hG' this

/-- **`diffCoeff` of a scalar endomorphism is the scalar.** -/
theorem diffCoeff_scalarIsogeny (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice) :
    diffCoeff (Isogeny.Hom.ofIsogeny (scalarIsogeny a h)) = a :=
  diffCoeff_eq_of_pullbackDifferential (by
    rw [Isogeny.Hom.pullbackDifferential_ofIsogeny]
    exact pullbackDifferential_scalarIsogeny a h)

end VasiuICM.TauCetiBridge.ScalarDiffCoeff
