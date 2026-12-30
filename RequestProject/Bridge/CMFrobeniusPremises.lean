import RequestProject.Bridge.CMFrobeniusLevel
import RequestProject.Bridge.CMScalarDiffCoeff

/-!
# Discharging premises of the CM main theorem at one Frobenius

* `degree_scalarIsogeny`: the degree of `z ↦ a z` is the index `[Λ' : a Λ]`;
  `mul_degree_mem`: with `d` that degree, `d Λ' ⊆ a Λ`.
* `eq_zero_of_diffCoeff_eq_zero`: in characteristic zero an endomorphism killing `ω` is zero.
* `frobenius_level'`: `FrobeniusLevel.frobenius_level` with `hφq`, `hdΛ` proved and the residue
  condition stated on the element of `F` that is `θ`.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing IsDedekindDomain NumberField WeierstrassCurve TauCeti TauCeti.Isogeny
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel WithZero

namespace VasiuICM.TauCetiBridge.FrobeniusPremises

open AnalyticCM

local notation "𝒪N" => _root_.NumberField.RingOfIntegers

variable {L L' : PeriodPair}

/-- **The degree of the scalar isogeny is the index `[Λ' : a Λ]`.** -/
theorem degree_scalarIsogeny (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    (scalarIsogeny a h).degree =
      (a • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup := by
  rw [Isogeny.degree_def, fieldPullback_scalarIsogeny]
  exact PeriodPair.finrank_fieldRange_scalarFunctionFieldHom a h

/-- With `d` the degree of `z ↦ a z`, `d Λ' ⊆ a Λ`. -/
theorem mul_degree_mem (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    ∀ x ∈ L'.lattice, ∃ y ∈ L.lattice, ((scalarIsogeny a h).degree : ℂ) * x = a * y := by
  intro x hx
  refine ⟨_, PeriodPair.relIndex_div_mul_mem_lattice a hx, ?_⟩
  rw [degree_scalarIsogeny]
  field_simp

/-- **In characteristic zero an endomorphism with `f^* ω = 0` is zero.** -/
theorem eq_zero_of_diffCoeff_eq_zero {F : Type*} [Field F] [CharZero F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] {f : Hom W W} (h : diffCoeff f = 0) :
    f = 0 := by
  rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨ψ, rfl⟩
  · rfl
  exfalso
  have := pullbackDifferential_eq_diffCoeff_smul (Hom.ofIsogeny ψ)
  rw [Hom.pullbackDifferential_ofIsogeny, h] at this
  exact Isogeny.ne_zero_of_pullbackDifferential_eq_smul ψ this rfl

/-- The differential constant of a descended scalar endomorphism is the scalar. -/
theorem algebraMap_diffCoeff (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F)
    {θ : ℂˣ} (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice)
    (φd : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hφd : φd.map (algebraMap F ℂ) = scalarIsogeny θ hθ) :
    algebraMap F ℂ (diffCoeff (Hom.ofIsogeny φd)) = θ := by
  rw [← VasiuICM.CMReducedLocal.diffCoeff_map, Hom.ofIsogeny_map, hφd]
  exact ScalarDiffCoeff.diffCoeff_scalarIsogeny θ hθ

/-- **The descended CM endomorphism satisfies the quadratic equation of `θ`.** -/
theorem quadratic_of_map (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F)
    {θ : ℂˣ} (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice) {b c : ℤ}
    (hθq : (θ : ℂ) ^ 2 - b * θ + c = 0)
    (φd : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hφd : φd.map (algebraMap F ℂ) = scalarIsogeny θ hθ) :
    (Hom.ofIsogeny φd) ^ 2 - b • (Hom.ofIsogeny φd) + c • 1 = 0 := by
  apply eq_zero_of_diffCoeff_eq_zero
  have hd := algebraMap_diffCoeff F h2 h3 hθ φd hφd
  apply (algebraMap F ℂ).injective
  have : diffCoeff ((Hom.ofIsogeny φd) ^ 2 - b • (Hom.ofIsogeny φd) + c • 1) =
      diffCoeff (Hom.ofIsogeny φd) ^ 2 - b * diffCoeff (Hom.ofIsogeny φd) + c := by
    change diffCoeffRingHom _ = _
    rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul,
      mul_one]
    rfl
  rw [this, map_zero]
  push_cast [hd]
  exact hθq


/-- **The `σ`-conjugate of the lattice curve over `F`**, from the curve over `ℂ`. -/
theorem latticeCurveOver_map_of_map (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F)
    (h2' : L'.g₂ ∈ F) (h3' : L'.g₃ ∈ F) (σ : ℂ ≃+* ℂ) (σF : F →+* F)
    (hσ : ∀ x : F, ((σF x : F) : ℂ) = σ x)
    (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve) :
    (latticeCurveOver L F h2 h3).map σF = latticeCurveOver L' F h2' h3' := by
  have h4 := congrArg WeierstrassCurve.a₄ hcurve
  have h6 := congrArg WeierstrassCurve.a₆ hcurve
  simp only [WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h4 h6
  ext
  · simp [latticeCurveOver]
  · simp [latticeCurveOver]
  · simp [latticeCurveOver]
  · rw [WeierstrassCurve.map_a₄, hσ]
    exact h4
  · rw [WeierstrassCurve.map_a₆, hσ]
    exact h6

section Conjugate

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A valuation-preserving automorphism, restricted to the valuation ring. -/
def integerHom (τ : K ≃+* K) (hτ : ∀ x, valuation K (τ x) = valuation K x) : 𝒪[K] →+* 𝒪[K] where
  toFun x := ⟨τ (x : K), by
    rw [Valuation.mem_integer_iff, hτ]; exact (Valuation.mem_integer_iff _ _).1 x.2⟩
  map_one' := Subtype.ext (map_one τ)
  map_mul' x y := Subtype.ext (map_mul τ (x : K) y)
  map_zero' := Subtype.ext (map_zero τ)
  map_add' x y := Subtype.ext (map_add τ (x : K) y)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem algebraMap_integerHom (τ : K ≃+* K) (hτ : ∀ x, valuation K (τ x) = valuation K x) :
    (algebraMap 𝒪[K] K).comp (integerHom τ hτ) = (τ : K →+* K).comp (algebraMap 𝒪[K] K) :=
  RingHom.ext fun _ ↦ rfl

/-- **Good reduction is preserved by a valuation-preserving automorphism.** -/
theorem hasGoodReduction_map (τ : K ≃+* K) (hτ : ∀ x, valuation K (τ x) = valuation K x)
    (W : WeierstrassCurve K) [IsMinimal 𝒪[K] W] [hW : (integralModel 𝒪[K] W).IsElliptic] :
    (W.map (τ : K →+* K)).HasGoodReduction 𝒪[K] := by
  have heq : ((integralModel 𝒪[K] W).map (integerHom τ hτ)).baseChange K =
      W.map (τ : K →+* K) := by
    conv_rhs => rw [← baseChange_integralModel_eq 𝒪[K] W]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map, algebraMap_integerHom]
  rw [← heq, hasGoodReduction_baseChange_iff_isUnit_algebraMap_Δ, map_Δ, Algebra.algebraMap_self,
    RingHom.id_apply]
  exact hW.isUnit.map _

/-- The integral model of the conjugate is elliptic. -/
theorem isElliptic_integralModel_map (τ : K ≃+* K) (hτ : ∀ x, valuation K (τ x) = valuation K x)
    (W : WeierstrassCurve K) [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic] :
    haveI := (hasGoodReduction_map τ hτ W).toIsMinimal
    (integralModel 𝒪[K] (W.map (τ : K →+* K))).IsElliptic := by
  have := (hasGoodReduction_map τ hτ W).toIsMinimal
  exact ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K] _).1 (hasGoodReduction_map τ hτ W)⟩

/-- **An equation with integral coefficients and unit discriminant has good reduction.** -/
theorem hasGoodReduction_of_integral (W : WeierstrassCurve K)
    (h₁ : valuation K W.a₁ ≤ 1) (h₂ : valuation K W.a₂ ≤ 1) (h₃ : valuation K W.a₃ ≤ 1)
    (h₄ : valuation K W.a₄ ≤ 1) (h₆ : valuation K W.a₆ ≤ 1) (hΔ : valuation K W.Δ = 1) :
    W.HasGoodReduction 𝒪[K] := by
  let Wi : WeierstrassCurve 𝒪[K] :=
    ⟨⟨W.a₁, h₁⟩, ⟨W.a₂, h₂⟩, ⟨W.a₃, h₃⟩, ⟨W.a₄, h₄⟩, ⟨W.a₆, h₆⟩⟩
  have hW : Wi.baseChange K = W := by ext <;> rfl
  rw [← hW, hasGoodReduction_baseChange_iff_isUnit_algebraMap_Δ, Algebra.algebraMap_self,
    RingHom.id_apply, (Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
  have : algebraMap 𝒪[K] K Wi.Δ = W.Δ := by rw [← WeierstrassCurve.map_Δ]; exact congrArg _ hW
  rw [this]
  exact hΔ

end Conjugate

/-- **The CM main theorem at one Frobenius, level `N`**, with the CM premises proved. -/
theorem frobenius_level' {L L' : PeriodPair} (F : IntermediateField ℚ ℂ) [NumberField F]
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) (h2' : L'.g₂ ∈ F) (h3' : L'.g₃ ∈ F) (σ : ℂ ≃+* ℂ)
    {E : Type} [Field E] [NumberField E] [Algebra E F]
    (σF : F ≃ₐ[E] F) (hσ : ∀ x : F, ((σF x : F) : ℂ) = σ x)
    (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve)
    (v : HeightOneSpectrum (𝒪N E)) (w : HeightOneSpectrum (𝒪N F))
    [w.asIdeal.LiesOver v.asIdeal]
    [IsGalois (v.adicCompletion E) (w.adicCompletion F)]
    [TauCeti.IsUnramified (v.adicCompletion E) (w.adicCompletion F)]
    (hfr : IsArithFrobAt (𝒪N E) σF w.asIdeal)
    {p : ℕ} [Fact p.Prime] (hq : Nat.card 𝓀[v.adicCompletion E] = p)
    [IsMinimal 𝒪[w.adicCompletion F] ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F))]
    [(integralModel 𝒪[w.adicCompletion F]
      ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F))).IsElliptic]
    {E' : Type*} [Field E'] [NumberField E']
    (hE : Module.finrank ℚ E' = 2) (pb : PowerBasis ℤ (𝓞 E')) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hθgen : pb.gen ^ 2 - b * pb.gen + c = 0)
    (hc : ¬ (p : ℤ) ∣ c) (h2p : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b) (r : ℤ)
    (hr : (p : ℤ) ∣ r ^ 2 - b * r + c) (hd : ¬ (p : ℤ) ∣ 2 * r - b)
    {m θ : ℂˣ} (hm : ∀ z ∈ L'.lattice, (m : ℂ) * z ∈ L.lattice)
    (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice) (hθq : (θ : ℂ) ^ 2 - b * θ + c = 0)
    (μd : Isogeny (latticeCurveOver L' F h2' h3').toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hμd : μd.map (algebraMap F ℂ) = scalarIsogeny m hm)
    (φd : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hφd : φd.map (algebraMap F ℂ) = scalarIsogeny θ hθ)
    (hμdeg : ¬ p ∣ μd.degree)
    (tθ : F) (htθ : (tθ : ℂ) = θ)
    (hdiff : ∃ a0 : 𝒪[w.adicCompletion F], (a0 : w.adicCompletion F) = algebraMap F _ tθ ∧
      IsLocalRing.residue 𝒪[w.adicCompletion F] a0 = (r : 𝓀[w.adicCompletion F]))
    (N : ℕ) (hNp : ¬ p ∣ N) (hdN : μd.degree ∣ N)
    (htor : ∀ z : ℂ, ((N * μd.degree : ℕ) : ℂ) * z ∈ L.lattice →
      z ∈ L.lattice ∨ (L.weierstrassP z ∈ F ∧ L.derivWeierstrassP z / 2 ∈ F)) :
    ∃ a e : ℤ, a ^ 2 + a * b * e + c * e ^ 2 = p * μd.degree ∧ (p : ℤ) ∣ a + e * r ∧
      (∀ z : ℂ, (N : ℂ) * z ∈ L.lattice →
        SigmaComplex.sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup) =
          (((m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z : ℂ) : ℂ ⧸ L'.lattice.toAddSubgroup)) ∧
      (∀ z : ℂ, (m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z ∈ L'.lattice ↔
        (p : ℂ) * z ∈ L.lattice ∧ ((θ : ℂ) - r) * z ∈ L.lattice) := by
  have := (hasGoodReduction_map (DecompositionFrob.σw v w ⟨σF, hfr.mem_stabilizer⟩)
    (DecompositionFrob.valuation_σw v w _) ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F))).toIsMinimal
  have := isElliptic_integralModel_map (DecompositionFrob.σw v w ⟨σF, hfr.mem_stabilizer⟩)
    (DecompositionFrob.valuation_σw v w _) ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F))
  have hdeg : μd.degree = (scalarIsogeny m hm).degree := by
    rw [← hμd]
    exact (Isogeny.degree_map μd (algebraMap F ℂ)).symm
  have hdc : diffCoeff (Hom.ofIsogeny φd) = tθ :=
    (algebraMap F ℂ).injective ((algebraMap_diffCoeff F h2 h3 hθ φd hφd).trans htθ.symm)
  refine FrobeniusLevel.frobenius_level F h2 h3 h2' h3' σ σF hσ hcurve
    (latticeCurveOver_map_of_map F h2 h3 h2' h3' σ (σF : F →+* F) hσ hcurve) v w hfr hq hE pb hdisc
    hθgen hc h2p hb r hr hd hm hθ hθq μd hμd φd hφd (quadratic_of_map F h2 h3 hθ hθq φd hφd)
    hμdeg (by rw [hdeg]; exact mul_degree_mem m hm) (by rw [hdc]; exact hdiff) N hNp hdN htor

/-- **The CM main theorem at one Frobenius, level `N`**, at a prime of good reduction. -/
theorem frobenius_level_of_good {L L' : PeriodPair} (F : IntermediateField ℚ ℂ) [NumberField F]
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) (h2' : L'.g₂ ∈ F) (h3' : L'.g₃ ∈ F) (σ : ℂ ≃+* ℂ)
    {E : Type} [Field E] [NumberField E] [Algebra E F]
    (σF : F ≃ₐ[E] F) (hσ : ∀ x : F, ((σF x : F) : ℂ) = σ x)
    (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve)
    (v : HeightOneSpectrum (𝒪N E)) (w : HeightOneSpectrum (𝒪N F))
    [w.asIdeal.LiesOver v.asIdeal]
    [IsGalois (v.adicCompletion E) (w.adicCompletion F)]
    [TauCeti.IsUnramified (v.adicCompletion E) (w.adicCompletion F)]
    (hfr : IsArithFrobAt (𝒪N E) σF w.asIdeal)
    {p : ℕ} [Fact p.Prime] (hq : Nat.card 𝓀[v.adicCompletion E] = p)
    (h4w : valuation (w.adicCompletion F)
      (algebraMap F (w.adicCompletion F) (latticeCurveOver L F h2 h3).a₄) ≤ 1)
    (h6w : valuation (w.adicCompletion F)
      (algebraMap F (w.adicCompletion F) (latticeCurveOver L F h2 h3).a₆) ≤ 1)
    (hΔw : valuation (w.adicCompletion F)
      (algebraMap F (w.adicCompletion F) (latticeCurveOver L F h2 h3).Δ) = 1)
    {E' : Type*} [Field E'] [NumberField E']
    (hE : Module.finrank ℚ E' = 2) (pb : PowerBasis ℤ (𝓞 E')) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hθgen : pb.gen ^ 2 - b * pb.gen + c = 0)
    (hc : ¬ (p : ℤ) ∣ c) (h2p : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b) (r : ℤ)
    (hr : (p : ℤ) ∣ r ^ 2 - b * r + c) (hd : ¬ (p : ℤ) ∣ 2 * r - b)
    {m θ : ℂˣ} (hm : ∀ z ∈ L'.lattice, (m : ℂ) * z ∈ L.lattice)
    (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice) (hθq : (θ : ℂ) ^ 2 - b * θ + c = 0)
    (μd : Isogeny (latticeCurveOver L' F h2' h3').toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hμd : μd.map (algebraMap F ℂ) = scalarIsogeny m hm)
    (φd : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hφd : φd.map (algebraMap F ℂ) = scalarIsogeny θ hθ)
    (hμdeg : ¬ p ∣ μd.degree)
    (tθ : F) (htθ : (tθ : ℂ) = θ)
    (hdiff : ∃ a0 : 𝒪[w.adicCompletion F], (a0 : w.adicCompletion F) = algebraMap F _ tθ ∧
      IsLocalRing.residue 𝒪[w.adicCompletion F] a0 = (r : 𝓀[w.adicCompletion F]))
    (N : ℕ) (hNp : ¬ p ∣ N) (hdN : μd.degree ∣ N)
    (htor : ∀ z : ℂ, ((N * μd.degree : ℕ) : ℂ) * z ∈ L.lattice →
      z ∈ L.lattice ∨ (L.weierstrassP z ∈ F ∧ L.derivWeierstrassP z / 2 ∈ F)) :
    ∃ a e : ℤ, a ^ 2 + a * b * e + c * e ^ 2 = p * μd.degree ∧ (p : ℤ) ∣ a + e * r ∧
      (∀ z : ℂ, (N : ℂ) * z ∈ L.lattice →
        SigmaComplex.sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup) =
          (((m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z : ℂ) : ℂ ⧸ L'.lattice.toAddSubgroup)) ∧
      (∀ z : ℂ, (m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z ∈ L'.lattice ↔
        (p : ℂ) * z ∈ L.lattice ∧ ((θ : ℂ) - r) * z ∈ L.lattice) := by
  have hgr : ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F)).HasGoodReduction
      𝒪[w.adicCompletion F] := by
    refine hasGoodReduction_of_integral _ ?_ ?_ ?_ h4w h6w ?_
    · simp [latticeCurveOver]
    · simp [latticeCurveOver]
    · simp [latticeCurveOver]
    · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; exact hΔw
  have := hgr.toIsMinimal
  have : (integralModel 𝒪[w.adicCompletion F]
      ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F))).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[w.adicCompletion F] _).1 hgr⟩
  exact frobenius_level' F h2 h3 h2' h3' σ σF hσ hcurve v w hfr hq hE pb hdisc hθgen hc h2p hb r
    hr hd hm hθ hθq μd hμd φd hφd hμdeg tθ htθ hdiff N hNp hdN htor

end VasiuICM.TauCetiBridge.FrobeniusPremises
