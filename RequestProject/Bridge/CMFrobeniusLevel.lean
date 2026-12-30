import RequestProject.Bridge.CMSigmaTransfer
import RequestProject.Bridge.CMLatticePrime

/-!
# The main theorem of complex multiplication at one Frobenius, at level `N` (CM-4e)

Let `Λ` be a lattice with CM by `θ`, `σ` a ring automorphism of `ℂ` with `σ E_Λ = E_Λ'`, and
`F ⊆ ℂ` a number field over which `E_Λ`, `E_Λ'`, `z ↦ θ z`, `z ↦ m z` (with `m Λ' ⊆ Λ`) and the
points of level `N d` are defined (`d = deg (z ↦ m z)`). If `σ` restricts on `F` to an arithmetic
Frobenius at a place `w` over a degree-one prime of residue characteristic `p ∤ N d c b`, then
`σ (z mod Λ) = γ z mod Λ'` on the points of level `N`, for `γ = m⁻¹ (a + e θ)` with `p ∣ a + e r`,
and `γ⁻¹ Λ' = 𝔭⁻¹ Λ` for `𝔭 = (p, θ - r)`.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing IsDedekindDomain NumberField WeierstrassCurve TauCeti TauCeti.Isogeny
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel WithZero

namespace VasiuICM.TauCetiBridge.FrobeniusLevel

open AnalyticCM

local notation "𝒪N" => _root_.NumberField.RingOfIntegers

theorem frobenius_level {L L' : PeriodPair} (F : IntermediateField ℚ ℂ) [NumberField F]
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) (h2' : L'.g₂ ∈ F) (h3' : L'.g₃ ∈ F) (σ : ℂ ≃+* ℂ)
    {E : Type} [Field E] [NumberField E] [Algebra E F]
    (σF : F ≃ₐ[E] F) (hσ : ∀ x : F, ((σF x : F) : ℂ) = σ x)
    (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve)
    (hWσ : (latticeCurveOver L F h2 h3).map (σF : F →+* F) = latticeCurveOver L' F h2' h3')
    (v : HeightOneSpectrum (𝒪N E)) (w : HeightOneSpectrum (𝒪N F))
    [w.asIdeal.LiesOver v.asIdeal]
    [IsGalois (v.adicCompletion E) (w.adicCompletion F)]
    [TauCeti.IsUnramified (v.adicCompletion E) (w.adicCompletion F)]
    (hfr : IsArithFrobAt (𝒪N E) σF w.asIdeal)
    {p : ℕ} [Fact p.Prime] (hq : Nat.card 𝓀[v.adicCompletion E] = p)
    [IsMinimal 𝒪[w.adicCompletion F] ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F))]
    [(integralModel 𝒪[w.adicCompletion F]
      ((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F))).IsElliptic]
    [IsMinimal 𝒪[w.adicCompletion F] (((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F)).map
      (DecompositionFrob.σw v w ⟨σF, hfr.mem_stabilizer⟩ :
        w.adicCompletion F →+* w.adicCompletion F))]
    [(integralModel 𝒪[w.adicCompletion F] (((latticeCurveOver L F h2 h3)⁄(w.adicCompletion F)).map
      (DecompositionFrob.σw v w ⟨σF, hfr.mem_stabilizer⟩ :
        w.adicCompletion F →+* w.adicCompletion F))).IsElliptic]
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
    (hφq : (Hom.ofIsogeny φd) ^ 2 - b • (Hom.ofIsogeny φd) + c • 1 = 0)
    (hμdeg : ¬ p ∣ μd.degree)
    (hdΛ : ∀ x ∈ L.lattice, ∃ y ∈ L'.lattice, (μd.degree : ℂ) * x = m * y)
    (hdiff : ∃ a0 : 𝒪[w.adicCompletion F], (a0 : w.adicCompletion F) =
        algebraMap F _ (diffCoeff (Hom.ofIsogeny φd)) ∧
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
  classical
  let μg : Hom ((latticeCurveOver L F h2 h3).map (σF : F →+* F)).toAffine
      (latticeCurveOver L F h2 h3).toAffine :=
    ReductionTower.castHom₂ hWσ.symm rfl (Hom.ofIsogeny μd)
  have hμg_deg : μg.degree = μd.degree :=
    (KillsOmega.degree_castHom₂ _ _ _).trans (Hom.degree_ofIsogeny _)
  have hμg_pt : ∀ R, μg.pointMap R = (Hom.ofIsogeny μd).pointMap
      (AddEquiv.cast (M := fun E : WeierstrassCurve F ↦ E.toAffine.Point) hWσ R) := fun R ↦ by
    have := ReductionTower.castHom₂_pointMap hWσ.symm rfl (Hom.ofIsogeny μd)
      (AddEquiv.cast (M := fun E : WeierstrassCurve F ↦ E.toAffine.Point) hWσ R)
    rw [ReductionTower.cast_symm_cast] at this
    exact this
  obtain ⟨a, e, hN, hres, hpt⟩ := SigmaGlobal.exists_mu_sigma_eq_global v w hfr hq (latticeCurveOver L F h2 h3) hE pb hdisc
    hθgen hc h2p hb r hr hd (Hom.ofIsogeny φd) hφq μg (by rwa [hμg_deg])
  rw [hμg_deg] at hN
  have hp : p.Prime := Fact.out
  -- `β = a + e θ` lies in `(p, θ - r)`
  have hβ : (p : ℤ) ∣ a + e * r := by
    obtain ⟨a0, ha0, hra0⟩ := hdiff
    have h0 := hres a0 ha0
    rw [hra0] at h0
    let _ : Fintype 𝓀[v.adicCompletion E] := Fintype.ofFinite _
    haveI : CharP 𝓀[v.adicCompletion E] p :=
      charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact hq)
    haveI : CharP 𝓀[w.adicCompletion F] p :=
      charP_of_injective_algebraMap (algebraMap 𝓀[v.adicCompletion E] 𝓀[w.adicCompletion F]).injective p
    exact (CharP.intCast_eq_zero_iff 𝓀[w.adicCompletion F] p _).1 (by push_cast; exact h0)
  have hd0 : μd.degree ≠ 0 := fun h ↦ hμdeg (h ▸ dvd_zero p)
  have hm0 : (m : ℂ) ≠ 0 := m.ne_zero
  -- `m s(z) ≡ β z` on the points of level `N d`
  have hs : ∀ z : ℂ, ((N * μd.degree : ℕ) : ℂ) * z ∈ L.lattice.toAddSubgroup →
      AnalyticSigma.mulMap L.lattice.toAddSubgroup L'.lattice.toAddSubgroup (fun x hx ↦ hm x hx)
        (SigmaComplex.sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup)) =
      ((((a : ℂ) + e * (θ : ℂ)) * z : ℂ) : ℂ ⧸ L.lattice.toAddSubgroup) := by
    intro z hz
    obtain ⟨Q, hQz⟩ := TorsionPoints.exists_point_mapAlong L F h2 h3 z (htor z hz)
    have hn : ¬ p ∣ N * μd.degree := fun h ↦ (hp.dvd_mul.1 h).elim hNp hμdeg
    have hnQ : (N * μd.degree) • Q = 0 := by
      apply Affine.Point.mapAlong_injective (algebraMap F ℂ) (algebraMap F ℂ).injective
      rw [← Affine.Point.mapAlongHom_apply, map_nsmul, Affine.Point.mapAlongHom_apply, hQz,
        Affine.Point.mapAlong_zero]
      exact (L.nsmul_weierstrassPoint_eq_zero_iff _ z).2 (by rw [nsmul_eq_mul]; exact hz)
    have hQ := hpt Q _ hn hnQ
    rw [hμg_pt] at hQ
    have H := SigmaTransfer.complex_identity F h2 h3 h2' h3' σ σF.toRingEquiv hσ hcurve hWσ hm hθ
      μd hμd φd hφd a e z Q hQz hQ
    exact SigmaComplex.mulMap_sC_eq σ hcurve hm hθ a e z H
  obtain ⟨hγΛ, hsz⟩ := AnalyticSigma.sigma_eq_of_mu_level L.lattice.toAddSubgroup
    L'.lattice.toAddSubgroup hm0 (fun x hx ↦ hm x hx) hd0 N hdΛ _ hs
  refine ⟨a, e, hN, hβ, hsz, fun z ↦ ?_⟩
  refine LatticePrime.lattice_eq_inv_prime (Λ := L.lattice.toAddSubgroup)
    (Λ' := L'.lattice.toAddSubgroup) hθq (fun x hx ↦ hθ x hx) hp hμdeg hd hN hβ hm0
    (fun x hx ↦ hm x hx) hdΛ hγΛ (fun z hz hγz ↦ ?_) z
  obtain ⟨k, hk⟩ := hdN
  have hNz : (N : ℂ) * z ∈ L.lattice.toAddSubgroup := by
    have : (N : ℂ) * z = (k : ℤ) • ((μd.degree : ℂ) * z) := by
      rw [hk, zsmul_eq_mul]; push_cast; ring
    rw [this]; exact AddSubgroup.zsmul_mem _ hz _
  have h1 := hsz z hNz
  rw [(QuotientAddGroup.eq_zero_iff _).2 hγz, ← map_zero (SigmaComplex.sC σ hcurve)] at h1
  exact (QuotientAddGroup.eq_zero_iff z).1 (SigmaComplex.sC_injective σ hcurve h1)

end VasiuICM.TauCetiBridge.FrobeniusLevel
