import RequestProject.Bridge.CMChebotarevFrob

/-!
# The CM main theorem at one Frobenius, at a prime chosen by Chebotarev

For `σ ∈ Aut(ℂ)` whose restriction to a Galois number field `F ⊆ ℂ` fixes `E`, Chebotarev over
`ℚ` gives a prime `w` of `F`, over a rational prime `p` outside any finite set, at which `σ|_F` is
the arithmetic Frobenius. Then `FrobeniusPremises.frobenius_level_of_good` applies at `w`, with
`r` the residue of `θ` at `w` (a rational integer, since `σ` fixes `θ` and acts as `y ↦ y^p` on
the residue field).
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing IsDedekindDomain NumberField WeierstrassCurve TauCeti TauCeti.Isogeny
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel WithZero

namespace VasiuICM.TauCetiBridge.FrobeniusExists

open AnalyticCM ChebotarevFrob FrobeniusPremises

local notation "𝒪N" => _root_.NumberField.RingOfIntegers


/-- **The CM main theorem at one Frobenius, level `N`, at a Chebotarev prime.** -/
theorem frobenius_exists {L L' : PeriodPair} (F : IntermediateField ℚ ℂ) [NumberField F]
    [IsGalois ℚ F]
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) (h2' : L'.g₂ ∈ F) (h3' : L'.g₃ ∈ F) (σ : ℂ ≃+* ℂ)
    {E : Type} [Field E] [NumberField E] [Algebra E F]
    (σF : F ≃ₐ[E] F) (hσ : ∀ x : F, ((σF x : F) : ℂ) = σ x)
    (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve)
    {E' : Type*} [Field E'] [NumberField E']
    (hE : Module.finrank ℚ E' = 2) (pb : PowerBasis ℤ (𝓞 E')) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hθgen : pb.gen ^ 2 - b * pb.gen + c = 0) (hb0 : b ≠ 0)
    {m θ : ℂˣ} (hm : ∀ z ∈ L'.lattice, (m : ℂ) * z ∈ L.lattice)
    (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice) (hθq : (θ : ℂ) ^ 2 - b * θ + c = 0)
    (μd : Isogeny (latticeCurveOver L' F h2' h3').toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hμd : μd.map (algebraMap F ℂ) = scalarIsogeny m hm)
    (φd : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hφd : φd.map (algebraMap F ℂ) = scalarIsogeny θ hθ)
    (t0 : E) (htθ : ((algebraMap E F t0 : F) : ℂ) = θ)
    (N : ℕ) (hN0 : N ≠ 0) (hdN : μd.degree ∣ N)
    (htor : ∀ z : ℂ, ((N * μd.degree : ℕ) : ℂ) * z ∈ L.lattice →
      z ∈ L.lattice ∨ (L.weierstrassP z ∈ F ∧ L.derivWeierstrassP z / 2 ∈ F)) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ 2 * b * c * (b ^ 2 - 4 * c) * μd.degree * N ∧
      ∃ r a e : ℤ, (p : ℤ) ∣ r ^ 2 - b * r + c ∧
        a ^ 2 + a * b * e + c * e ^ 2 = p * μd.degree ∧ (p : ℤ) ∣ a + e * r ∧
        (∀ z : ℂ, (N : ℂ) * z ∈ L.lattice →
          SigmaComplex.sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup) =
            (((m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z : ℂ) : ℂ ⧸ L'.lattice.toAddSubgroup)) ∧
        (∀ z : ℂ, (m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z ∈ L'.lattice ↔
          (p : ℂ) * z ∈ L.lattice ∧ ((θ : ℂ) - r) * z ∈ L.lattice) := by
  classical
  set tθ : F := algebraMap E F t0 with htθdef
  set M : ℤ := 2 * b * c * (b ^ 2 - 4 * c) * μd.degree * N with hMdef
  have hc0 : c ≠ 0 := by rintro rfl; nlinarith [sq_nonneg b]
  have hdisc0 : b ^ 2 - 4 * c ≠ 0 := hdisc.ne
  have hM0 : M ≠ 0 := by
    simp only [hMdef]
    have := μd.degree_ne_zero
    positivity
  have hΔ0 : (latticeCurveOver L F h2 h3).Δ ≠ 0 := (latticeCurveOver L F h2 h3).isUnit_Δ.ne_zero
  -- bad primes of `F`
  set Bw : Set (HeightOneSpectrum (𝒪N F)) :=
    HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₄ ∪ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₆ ∪
      HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ ∪ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ⁻¹ ∪
      HeightOneSpectrum.Support (𝒪N F) tθ with hBwdef
  have hBw : Bw.Finite :=
    ((((HeightOneSpectrum.Support.finite _ _).union (HeightOneSpectrum.Support.finite _ _)).union
      (HeightOneSpectrum.Support.finite _ _)).union (HeightOneSpectrum.Support.finite _ _)).union
      (HeightOneSpectrum.Support.finite _ _)
  set B : Set (HeightOneSpectrum (𝒪N ℚ)) :=
    {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ (M.natAbs).divisors} ∪
      ⋃ w ∈ Bw, {𝔭 | w.asIdeal.under (𝒪N ℚ) = 𝔭.asIdeal} with hBdef
  have hB : B.Finite := by
    refine (finite_setOf_absNorm_mem _ (Nat.divisors _).finite_toSet).union
      (hBw.biUnion fun w _ ↦ ?_)
    refine Set.Subsingleton.finite fun 𝔭 h𝔭 𝔭' h𝔭' ↦ ?_
    exact HeightOneSpectrum.ext (h𝔭.symm.trans h𝔭')
  obtain ⟨𝔭, h𝔭B, hur, ⟨Q, hQ⟩, hfrQ⟩ := exists_isArithFrobAt (σF.restrictScalars ℚ) B hB
  obtain ⟨hQp, hQlo⟩ := hQ
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  have hQmax : Q.IsMaximal := hQp.isMaximal hQ0
  obtain ⟨hcard, hfr⟩ := card_eq_and_isArithFrobAt σF Q hQ0 hfrQ
  let w : HeightOneSpectrum (𝒪N F) := ⟨Q, hQp, hQ0⟩
  let v : HeightOneSpectrum (𝒪N E) :=
    ⟨Q.under (𝒪N E), inferInstance, Ideal.under_ne_bot (𝒪N E) hQ0⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  set p := Ideal.absNorm 𝔭.asIdeal with hpdef
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭
  have : Fact p.Prime := ⟨hp⟩
  have hunder : Q.under (𝒪N ℚ) = 𝔭.asIdeal := hQlo.over.symm
  have hq : Nat.card 𝓀[v.adicCompletion E] = p := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, Ideal.absNorm_eq_natCard]
    change Nat.card (𝒪N E ⧸ Q.under (𝒪N E)) = _
    rw [hcard, hunder, hpdef, Ideal.absNorm_eq_natCard]
  have : IsGalois E F := IsGalois.tower_top_of_isGalois ℚ E F
  have : IsGalois (v.adicCompletion E) (w.adicCompletion F) :=
    HeightOneSpectrum.isGalois_adicCompletion v w
  have : TauCeti.IsUnramified (v.adicCompletion E) (w.adicCompletion F) :=
    isUnramified_adicCompletion_of_rat v w (hur Q)
  have hwB : w ∉ Bw := fun hw ↦ h𝔭B (Or.inr (Set.mem_biUnion hw hunder))
  have hpM : ¬ (p : ℤ) ∣ M := by
    intro h
    apply h𝔭B
    refine Or.inl (Nat.mem_divisors.2 ⟨?_, Int.natAbs_ne_zero.2 hM0⟩)
    exact Int.natCast_dvd.1 h
  -- good reduction and integrality at `w`
  have hS4 : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₄ :=
    fun h ↦ hwB (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hS6 : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₆ :=
    fun h ↦ hwB (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hSΔ : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ := fun h ↦ hwB (Or.inl (Or.inl (Or.inr h)))
  have hSΔi : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ⁻¹ := fun h ↦ hwB (Or.inl (Or.inr h))
  have hSt : w ∉ HeightOneSpectrum.Support (𝒪N F) tθ := fun h ↦ hwB (Or.inr h)
  have h4w := (valuation_algebraMap_le_one_iff w (latticeCurveOver L F h2 h3).a₄).2 (not_lt.1 hS4)
  have h6w := (valuation_algebraMap_le_one_iff w (latticeCurveOver L F h2 h3).a₆).2 (not_lt.1 hS6)
  have hΔw := (valuation_algebraMap_eq_one_iff w (latticeCurveOver L F h2 h3).Δ).2
    (valuation_eq_one_of_notMem_support w hΔ0 hSΔ hSΔi)
  -- `θ` at `w`
  have htθq : tθ ^ 2 - b * tθ + c = 0 := by
    apply Subtype.coe_injective
    push_cast
    rw [htθ]
    exact hθq
  let a0 : 𝒪[w.adicCompletion F] := ⟨algebraMap F (w.adicCompletion F) tθ,
    (Valuation.mem_integer_iff _ _).2 ((valuation_algebraMap_le_one_iff w tθ).2 (not_lt.1 hSt))⟩
  let _ : Fintype 𝓀[v.adicCompletion E] := Fintype.ofFinite _
  have : CharP 𝓀[v.adicCompletion E] p :=
    charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact hq)
  have : CharP 𝓀[w.adicCompletion F] p :=
    charP_of_injective_algebraMap
      (algebraMap 𝓀[v.adicCompletion E] 𝓀[w.adicCompletion F]).injective p
  have hfix : ReductionAut.σbar (valuation (w.adicCompletion F))
      (DecompositionFrob.σw v w ⟨σF, hfr.mem_stabilizer⟩) (DecompositionFrob.valuation_σw v w _)
      (IsLocalRing.residue 𝒪[w.adicCompletion F] a0) =
      IsLocalRing.residue 𝒪[w.adicCompletion F] a0 := by
    refine (ReductionAut.σbar_residue _ _ _ a0).trans ?_
    congr 1
    apply Subtype.ext
    change DecompositionFrob.σw v w ⟨σF, hfr.mem_stabilizer⟩ (algebraMap F _ tθ) = algebraMap F _ tθ
    rw [DecompositionFrob.σw_algebraMap]
    simp [tθ]
  have hpow := DecompositionFrob.σbar_σw_eq_pow v w hfr (IsLocalRing.residue 𝒪[w.adicCompletion F] a0)
  rw [hfix, hq] at hpow
  obtain ⟨n, hn⟩ := exists_natCast_eq_of_pow_eq hpow.symm
  set r : ℤ := (n : ℤ) with hrdef
  have hres : IsLocalRing.residue 𝒪[w.adicCompletion F] a0 = (r : 𝓀[w.adicCompletion F]) := by
    rw [hrdef, Int.cast_natCast, hn]
  -- `r` is a root of `X² - bX + c` modulo `p`
  have hr : (p : ℤ) ∣ r ^ 2 - b * r + c := by
    rw [← CharP.intCast_eq_zero_iff 𝓀[w.adicCompletion F] p]
    have ha0 : a0 ^ 2 - b * a0 + c = 0 := by
      apply Subtype.coe_injective
      change (algebraMap F (w.adicCompletion F) tθ) ^ 2 - b * algebraMap F _ tθ + c = 0
      have := congrArg (algebraMap F (w.adicCompletion F)) htθq
      simpa using this
    have := congrArg (IsLocalRing.residue 𝒪[w.adicCompletion F]) ha0
    rw [map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast, hres, map_zero] at this
    push_cast
    exact this
  have hdvdM : ∀ k : ℤ, k ∣ M → ¬ (p : ℤ) ∣ k := fun k hk hpk ↦ hpM (hpk.trans hk)
  have hc : ¬ (p : ℤ) ∣ c := hdvdM c ⟨2 * b * (b ^ 2 - 4 * c) * μd.degree * N, by simp only [hMdef]; ring⟩
  have hb : ¬ (p : ℤ) ∣ b := hdvdM b ⟨2 * c * (b ^ 2 - 4 * c) * μd.degree * N, by simp only [hMdef]; ring⟩
  have hdisc' : ¬ (p : ℤ) ∣ b ^ 2 - 4 * c :=
    hdvdM _ ⟨2 * b * c * μd.degree * N, by simp only [hMdef]; ring⟩
  have h2p : p ≠ 2 := by
    intro hp2
    refine hdvdM 2 ⟨b * c * (b ^ 2 - 4 * c) * μd.degree * N, by simp only [hMdef]; ring⟩ ?_
    rw [hp2]; norm_num
  have hμdeg : ¬ p ∣ μd.degree := fun h ↦ hdvdM μd.degree
    ⟨2 * b * c * (b ^ 2 - 4 * c) * N, by simp only [hMdef]; ring⟩ (Int.natCast_dvd_natCast.2 h)
  have hNp : ¬ p ∣ N := fun h ↦ hdvdM N
    ⟨2 * b * c * (b ^ 2 - 4 * c) * μd.degree, by simp only [hMdef]; ring⟩ (Int.natCast_dvd_natCast.2 h)
  have hd : ¬ (p : ℤ) ∣ 2 * r - b := by
    intro h
    apply hdisc'
    have : b ^ 2 - 4 * c = (2 * r - b) ^ 2 - 4 * (r ^ 2 - b * r + c) := by ring
    rw [this]
    exact dvd_sub (dvd_pow h two_ne_zero) (dvd_mul_of_dvd_right hr _)
  have htθC : ((tθ : F) : ℂ) = θ := htθ
  obtain ⟨a, e, hN, hβ, hsz, hlat⟩ := frobenius_level_of_good F h2 h3 h2' h3' σ σF hσ hcurve v w
    hfr hq h4w h6w hΔw hE pb hdisc hθgen hc h2p hb r hr hd hm hθ hθq μd hμd φd hφd hμdeg tθ htθC
    ⟨a0, rfl, hres⟩ N hNp hdN htor
  exact ⟨p, hp, hpM, r, a, e, hr, hN, hβ, hsz, hlat⟩

end VasiuICM.TauCetiBridge.FrobeniusExists
