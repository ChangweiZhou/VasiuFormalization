import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-! # Bridge to TauCeti: good reduction at almost all primes (CM-4d of the plan for `CMMainTheorem`)

An elliptic curve `W` over a number field `F` has good reduction at every height-one prime `u` of
`𝓞 F` outside a finite set: after a change of variables over `F_u` the curve has good reduction
at the valuative ring of integers `𝒪[F_u]`, which is the form TauCeti's and formal-papers' local
results (Néron–Ogg–Shafarevich, potential good reduction of CM curves) use. The proof takes an
integral model over `𝓞 F` (`WeierstrassCurve.exists_smul_isIntegral`) and the finitely many
primes containing its discriminant; outside them TauCeti's
`hasGoodReduction_baseChange_adicCompletion` applies.
-/

noncomputable section

namespace VasiuICM.TauCetiBridge

open WeierstrassCurve IsDedekindDomain NumberField ValuativeRel

variable {F : Type*} [Field F] [NumberField F]

/-- The primes containing a nonzero integer are finitely many. -/
lemma finite_setOf_mem_asIdeal {x : 𝓞 F} (hx : x ≠ 0) :
    {u : HeightOneSpectrum (𝓞 F) | x ∈ u.asIdeal}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) (algebraMap (𝓞 F) F x)⁻¹).subset ?_
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu
  simp only [HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀,
    HeightOneSpectrum.valuation_of_algebraMap]
  have hlt : u.intValuation x < 1 := (u.intValuation_lt_one_iff_mem x).mpr hu
  have hne : u.intValuation x ≠ 0 := u.intValuation_ne_zero x hx
  exact one_lt_inv_iff₀.mpr ⟨pos_iff_ne_zero.mpr hne, hlt⟩

/-- **CM-4d.** An elliptic curve over a number field has good reduction, after a change of
variables, at all but finitely many height-one primes. -/
theorem finite_not_exists_hasGoodReduction (W : WeierstrassCurve F) [W.IsElliptic] :
    {u : HeightOneSpectrum (𝓞 F) | ¬ ∃ C : VariableChange (u.adicCompletion F),
      (C • W.baseChange (u.adicCompletion F)).HasGoodReduction 𝒪[u.adicCompletion F]}.Finite := by
  obtain ⟨C₀, hC₀⟩ := exists_smul_isIntegral (𝓞 F) W
  set W₀ := integralModel (𝓞 F) (C₀ • W)
  have hW₀ : W₀.baseChange F = C₀ • W := baseChange_integralModel_eq (𝓞 F) (C₀ • W)
  have hΔ : W₀.Δ ≠ 0 := by
    intro h
    have h' : (W₀.baseChange F).Δ = 0 := by
      rw [WeierstrassCurve.baseChange, map_Δ, h, map_zero]
    rw [hW₀] at h'
    exact (C₀ • W).isUnit_Δ.ne_zero h'
  refine (finite_setOf_mem_asIdeal hΔ).subset ?_
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu ⊢
  by_contra hmem
  apply hu
  set Cu : WeierstrassCurve (u.adicCompletionIntegers F) :=
    W₀.map (algebraMap (𝓞 F) (u.adicCompletionIntegers F))
  have hunit : IsUnit Cu.Δ := by
    rw [map_Δ, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hmem
  haveI : Cu.IsElliptic := ⟨hunit⟩
  have hbase : Cu.baseChange (u.adicCompletion F) =
      (C₀.map (algebraMap F (u.adicCompletion F))) • W.baseChange (u.adicCompletion F) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_variableChange, ← hW₀,
      WeierstrassCurve.baseChange, map_map, map_map]
    congr 1
  refine ⟨C₀.map (algebraMap F (u.adicCompletion F)), ?_⟩
  rw [← hbase]
  infer_instance

end VasiuICM.TauCetiBridge
