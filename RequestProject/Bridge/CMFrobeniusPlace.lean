import RequestProject.Bridge.CMFrobeniusExists
import RequestProject.Bridge.CMRayClass
import RequestProject.Bridge.CMRatAdeles
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel

/-!
# Exposing the Chebotarev place and ray-class idele decomposition at level `N`

This module upgrades `CMFrobeniusExists.frobenius_exists` to also return the Chebotarev places
`w | v | p` together with `(p : 𝓞 E) ∈ v.asIdeal`, `pb.gen - (r : 𝓞 E) ∈ v.asIdeal`, and
`IsArithFrobAt (𝓞 E) σF w.asIdeal`. Combining this with `CMRayClass` on
`rayClassField (Modulus.spanNat E N)` yields the finite-idele decomposition
`a * unitsOfAdicCompletion E v π_v = unitEmbedding (𝓞 E) E k * toFiniteIdele (𝓞 E) E x_u`
with `x_u ∈ ideleCongruenceSubgroup (Modulus.spanNat E N)`, and the placewise valuation
characterization of `(unitsOfAdicCompletion E v π_v) * y ∈ integralAdeles (𝓞 E) E`.
-/

set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open TensorProduct ValuativeRel IsLocalRing IsDedekindDomain NumberField WeierstrassCurve TauCeti TauCeti.Isogeny
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel WithZero nonZeroDivisors

namespace VasiuICM.TauCetiBridge.FrobeniusPlace

open AnalyticCM ChebotarevFrob FrobeniusPremises RayClass

local notation "𝒪N" => _root_.NumberField.RingOfIntegers

/-- **Chebotarev Frobenius at level `N`, exposing the places `v` of `E` and `w` of `F`.** -/
theorem frobenius_exists_with_place {L L' : PeriodPair} (F : IntermediateField ℚ ℂ) [NumberField F]
    [IsGalois ℚ F]
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) (h2' : L'.g₂ ∈ F) (h3' : L'.g₃ ∈ F) (σ : ℂ ≃+* ℂ)
    {E : Type} [Field E] [NumberField E] [Algebra E F]
    (σF : F ≃ₐ[E] F) (hσ : ∀ x : F, ((σF x : F) : ℂ) = σ x)
    (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve)
    (hE : Module.finrank ℚ E = 2) (pb : PowerBasis ℤ (𝓞 E)) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hθgen : pb.gen ^ 2 - b * pb.gen + c = 0) (hb0 : b ≠ 0)
    {m θ : ℂˣ} (hm : ∀ z ∈ L'.lattice, (m : ℂ) * z ∈ L.lattice)
    (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice) (hθq : (θ : ℂ) ^ 2 - b * θ + c = 0)
    (μd : Isogeny (latticeCurveOver L' F h2' h3').toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hμd : μd.map (algebraMap F ℂ) = scalarIsogeny m hm)
    (φd : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hφd : φd.map (algebraMap F ℂ) = scalarIsogeny θ hθ)
    (htθ : ((algebraMap E F (algebraMap (𝓞 E) E pb.gen) : F) : ℂ) = θ)
    (N : ℕ) (hN0 : N ≠ 0) (hdN : μd.degree ∣ N)
    (htor : ∀ z : ℂ, ((N * μd.degree : ℕ) : ℂ) * z ∈ L.lattice →
      z ∈ L.lattice ∨ (L.weierstrassP z ∈ F ∧ L.derivWeierstrassP z / 2 ∈ F)) :
    ∃ (p : ℕ) (v : HeightOneSpectrum (𝒪N E)) (w : HeightOneSpectrum (𝒪N F)),
      p.Prime ∧ ¬ (p : ℤ) ∣ 2 * b * c * (b ^ 2 - 4 * c) * μd.degree * N ∧
      w.asIdeal.LiesOver v.asIdeal ∧ IsArithFrobAt (𝒪N E) σF w.asIdeal ∧
      (p : 𝒪N E) ∈ v.asIdeal ∧
      ∃ r a e : ℤ, pb.gen - (r : 𝒪N E) ∈ v.asIdeal ∧
        (p : ℤ) ∣ r ^ 2 - b * r + c ∧
        a ^ 2 + a * b * e + c * e ^ 2 = p * μd.degree ∧ (p : ℤ) ∣ a + e * r ∧
        (∀ z : ℂ, (N : ℂ) * z ∈ L.lattice →
          SigmaComplex.sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup) =
            (((m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z : ℂ) : ℂ ⧸ L'.lattice.toAddSubgroup)) ∧
        (∀ z : ℂ, (m : ℂ)⁻¹ * (a + e * (θ : ℂ)) * z ∈ L'.lattice ↔
          (p : ℂ) * z ∈ L.lattice ∧ ((θ : ℂ) - r) * z ∈ L.lattice) := by
  classical
  set t0 : E := algebraMap (𝓞 E) E pb.gen
  set tθ : F := algebraMap E F t0 with htθdef
  set M : ℤ := 2 * b * c * (b ^ 2 - 4 * c) * μd.degree * N with hMdef
  have hc0 : c ≠ 0 := by rintro rfl; nlinarith [sq_nonneg b]
  have hdisc0 : b ^ 2 - 4 * c ≠ 0 := hdisc.ne
  have hM0 : M ≠ 0 := by
    simp only [hMdef]
    have := μd.degree_ne_zero
    positivity
  have hΔ0 : (latticeCurveOver L F h2 h3).Δ ≠ 0 := (latticeCurveOver L F h2 h3).isUnit_Δ.ne_zero
  set Bw : Set (HeightOneSpectrum (𝒪N F)) :=
    HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₄ ∪
      HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₆ ∪
      HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ ∪
      HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ⁻¹ ∪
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
  have : Q.IsMaximal := hQp.isMaximal hQ0
  obtain ⟨hcard, hfr⟩ := card_eq_and_isArithFrobAt σF Q hQ0 hfrQ
  let w : HeightOneSpectrum (𝒪N F) := ⟨Q, hQp, hQ0⟩
  let v : HeightOneSpectrum (𝒪N E) :=
    ⟨Q.under (𝒪N E), inferInstance, Ideal.under_ne_bot (𝒪N E) hQ0⟩
  have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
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
  have hS4 : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₄ :=
    fun h ↦ hwB (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hS6 : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).a₆ :=
    fun h ↦ hwB (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hSΔ : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ :=
    fun h ↦ hwB (Or.inl (Or.inl (Or.inr h)))
  have hSΔi : w ∉ HeightOneSpectrum.Support (𝒪N F) (latticeCurveOver L F h2 h3).Δ⁻¹ :=
    fun h ↦ hwB (Or.inl (Or.inr h))
  have hSt : w ∉ HeightOneSpectrum.Support (𝒪N F) tθ := fun h ↦ hwB (Or.inr h)
  have h4w := (valuation_algebraMap_le_one_iff w (latticeCurveOver L F h2 h3).a₄).2 (not_lt.1 hS4)
  have h6w := (valuation_algebraMap_le_one_iff w (latticeCurveOver L F h2 h3).a₆).2 (not_lt.1 hS6)
  have hΔw := (valuation_algebraMap_eq_one_iff w (latticeCurveOver L F h2 h3).Δ).2
    (valuation_eq_one_of_notMem_support w hΔ0 hSΔ hSΔi)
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
  -- `(p : 𝓞 E) ∈ v.asIdeal`
  have hpv : (p : 𝒪N E) ∈ v.asIdeal := by
    have hpQ : (p : 𝒪N ℚ) ∈ 𝔭.asIdeal :=
      (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd 𝔭).mpr dvd_rfl
    rw [← hunder] at hpQ
    have hpF : (p : 𝒪N F) ∈ Q := by
      simpa [Ideal.mem_under] using hpQ
    change algebraMap (𝒪N E) (𝒪N F) (p : 𝒪N E) ∈ Q
    simpa using hpF
  -- `pb.gen - r ∈ v.asIdeal`
  have hrv : pb.gen - (r : 𝒪N E) ∈ v.asIdeal := by
    change algebraMap (𝒪N E) (𝒪N F) (pb.gen - (r : 𝒪N E)) ∈ w.asIdeal
    set xF : 𝒪N F := algebraMap (𝒪N E) (𝒪N F) (pb.gen - (r : 𝒪N E))
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) w xF]
    have hx_eq : algebraMap F (w.adicCompletion F) (algebraMap (𝒪N F) F xF) =
        ((a0 - (r : 𝒪[w.adicCompletion F]) : 𝒪[w.adicCompletion F]) : w.adicCompletion F) := by
      have hcomm : algebraMap (𝒪N F) F (algebraMap (𝒪N E) (𝒪N F) pb.gen) = tθ := by
        rw [htθdef]
        exact IsScalarTower.algebraMap_apply (𝒪N E) (𝒪N F) F pb.gen |>.symm.trans
          (IsScalarTower.algebraMap_apply (𝒪N E) E F pb.gen)
      simp only [xF, map_sub, map_intCast, hcomm, AddSubgroupClass.coe_sub]
      rfl
    have hres0 : IsLocalRing.residue 𝒪[w.adicCompletion F] (a0 - (r : 𝒪[w.adicCompletion F])) = 0 := by
      rw [map_sub, hres, map_intCast, sub_self]
    have hmax : a0 - (r : 𝒪[w.adicCompletion F]) ∈ IsLocalRing.maximalIdeal 𝒪[w.adicCompletion F] :=
      (IsLocalRing.residue_eq_zero_iff _).mp hres0
    have hvlt : valuation (w.adicCompletion F)
        ((a0 - (r : 𝒪[w.adicCompletion F]) : 𝒪[w.adicCompletion F]) : w.adicCompletion F) < 1 :=
      (Valuation.mem_maximalIdeal_iff _ _).mp hmax
    rw [← hx_eq, (ValuativeRel.isEquiv (ValuativeRel.valuation (w.adicCompletion F))
      (Valued.v : Valuation (w.adicCompletion F) ℤᵐ⁰)).lt_one_iff_lt_one] at hvlt
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hvlt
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
  exact ⟨p, v, w, hp, hpM, hlo, hfr, hpv, r, a, e, hrv, hr, hN, hβ, hsz, hlat⟩

/-- The Chebotarev prime ideal `v.asIdeal` of `𝓞 E` is generated by `(p, pb.gen - r)`. -/
theorem v_asIdeal_eq_span {E : Type*} [Field E] [NumberField E] (pb : PowerBasis ℤ (𝓞 E))
    (hdim : pb.dim = 2) {p : ℕ} (hp : p.Prime) {r : ℤ} (v : HeightOneSpectrum (𝓞 E))
    (hpv : (p : 𝓞 E) ∈ v.asIdeal) (hrv : pb.gen - (r : 𝓞 E) ∈ v.asIdeal) :
    v.asIdeal = Ideal.span {(p : 𝓞 E), pb.gen - (r : 𝓞 E)} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.insert_subset hpv (Set.singleton_subset_iff.mpr hrv)))
  intro x hx
  let B : Module.Basis (Fin 2) ℤ (𝓞 E) := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by
    simp [B]
  have hB1 : B 1 = pb.gen := by
    simp [B]
  have hrepr := B.sum_repr x
  rw [Fin.sum_univ_two, hB0, hB1] at hrepr
  set x₀ : ℤ := B.repr x 0
  set x₁ : ℤ := B.repr x 1
  have hx_eq : x = ((x₀ + x₁ * r : ℤ) : 𝓞 E) + (x₁ : 𝓞 E) * (pb.gen - (r : 𝓞 E)) := by
    have : x₀ • (1 : 𝓞 E) + x₁ • pb.gen =
        ((x₀ + x₁ * r : ℤ) : 𝓞 E) + (x₁ : 𝓞 E) * (pb.gen - (r : 𝓞 E)) := by
      simp only [zsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [← hrepr, this]
  have hnv : ((x₀ + x₁ * r : ℤ) : 𝓞 E) ∈ v.asIdeal := by
    have h1 : ((x₀ + x₁ * r : ℤ) : 𝓞 E) = x - (x₁ : 𝓞 E) * (pb.gen - (r : 𝓞 E)) := by
      rw [hx_eq, add_sub_cancel_right]
    rw [h1]
    exact v.asIdeal.sub_mem hx (v.asIdeal.mul_mem_left _ hrv)
  have hdvd : (p : ℤ) ∣ x₀ + x₁ * r := by
    by_contra hnd
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop : IsCoprime (p : ℤ) (x₀ + x₁ * r) :=
      (Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr hnd
    obtain ⟨u, w, huw⟩ := hcop
    have h1_mem : (1 : 𝓞 E) ∈ v.asIdeal := by
      have huw' : (u : 𝓞 E) * (p : 𝓞 E) + (w : 𝓞 E) * ((x₀ + x₁ * r : ℤ) : 𝓞 E) = 1 := by
        exact_mod_cast huw
      rw [← huw']
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpv) (v.asIdeal.mul_mem_left _ hnv)
    exact v.isPrime.ne_top (v.asIdeal.eq_top_iff_one.mpr h1_mem)
  obtain ⟨q, hq⟩ := hdvd
  rw [hx_eq, hq]
  have hp_mem : (p : 𝓞 E) ∈ Ideal.span {(p : 𝓞 E), pb.gen - (r : 𝓞 E)} :=
    Ideal.subset_span (by simp)
  have hr_mem : pb.gen - (r : 𝓞 E) ∈ Ideal.span {(p : 𝓞 E), pb.gen - (r : 𝓞 E)} :=
    Ideal.subset_span (by simp)
  push_cast
  rw [mul_comm (p : 𝓞 E) (q : 𝓞 E)]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp_mem) (Ideal.mul_mem_left _ _ hr_mem)

/-- Valuation characterization of `v⁻¹ = {y ∈ E | p * y ∈ 𝓞 E ∧ (pb.gen - r) * y ∈ 𝓞 E}` via any
local uniformizer `π_v` at `v`. -/
theorem unitsOfAdicCompletion_mul_mem_integralAdeles_iff {E : Type*} [Field E] [NumberField E]
    (pb : PowerBasis ℤ (𝓞 E)) {p : ℕ} {r : ℤ} (v : HeightOneSpectrum (𝓞 E))
    (hv_span : v.asIdeal = Ideal.span {(p : 𝓞 E), pb.gen - (r : 𝓞 E)})
    {π_v : (v.adicCompletion E)ˣ} (hπ : IsUniformizer (v.adicCompletion E) π_v) (y : E) :
    (FiniteAdeleRing.unitsOfAdicCompletion E v π_v : FiniteAdeleRing (𝓞 E) E) *
        algebraMap E (FiniteAdeleRing (𝓞 E) E) y ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ↔
      algebraMap E (FiniteAdeleRing (𝓞 E) E) ((p : E) * y) ∈
          FiniteAdeleRing.integralAdeles (𝓞 E) E ∧
        algebraMap E (FiniteAdeleRing (𝓞 E) E) ((algebraMap (𝓞 E) E pb.gen - r) * y) ∈
          FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  have hπ_val : Valued.v (π_v : v.adicCompletion E) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ
  have hval_alg : ∀ (w' : HeightOneSpectrum (𝓞 E)) (x : E),
      Valued.v ((algebraMap E (FiniteAdeleRing (𝓞 E) E) x) w') = w'.valuation E x := by
    intro w' x
    change Valued.v (algebraMap E (w'.adicCompletion E) x) = _
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hmem_int : ∀ (a : FiniteAdeleRing (𝓞 E) E),
      a ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ↔
        ∀ w' : HeightOneSpectrum (𝓞 E), Valued.v (a w') ≤ 1 := by
    intro a
    rw [FiniteAdeleRing.mem_integralAdeles]
    exact forall_congr' fun w' ↦ HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E w'
  set g₁ : 𝓞 E := (p : 𝓞 E)
  set g₂ : 𝓞 E := pb.gen - (r : 𝓞 E)
  have hg₁E : algebraMap (𝓞 E) E g₁ = (p : E) := by simp [g₁]
  have hg₂E : algebraMap (𝓞 E) E g₂ = algebraMap (𝓞 E) E pb.gen - r := by simp [g₂]
  have hg₁v : g₁ ∈ v.asIdeal := by rw [hv_span]; exact Ideal.subset_span (by simp [g₁])
  have hg₂v : g₂ ∈ v.asIdeal := by rw [hv_span]; exact Ideal.subset_span (by simp [g₂])
  rw [hmem_int, hmem_int, hmem_int]
  constructor
  · intro h
    have h_at_v : WithZero.exp (-1) * v.valuation E y ≤ 1 := by
      have hv := h v
      rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.coe_unitsOfAdicCompletion_apply,
        FiniteAdeleRing.ofAdicCompletion_apply_self, map_mul, hπ_val, hval_alg] at hv
      exact hv
    have h_away : ∀ w' ≠ v, w'.valuation E y ≤ 1 := by
      intro w' hw'
      have hw := h w'
      rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.coe_unitsOfAdicCompletion_apply,
        FiniteAdeleRing.ofAdicCompletion_apply_of_ne E hw', one_mul, hval_alg] at hw
      exact hw
    have check_gen : ∀ (g : 𝓞 E), g ∈ v.asIdeal →
        ∀ w' : HeightOneSpectrum (𝓞 E),
          Valued.v ((algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E g * y)) w') ≤ 1 := by
      intro g hgv w'
      rw [hval_alg, map_mul, w'.valuation_of_algebraMap]
      rcases eq_or_ne w' v with rfl | hw'
      · have hgv1 : w'.intValuation g ≤ WithZero.exp (-1) :=
          (w'.intValuation_le_pow_iff_mem g 1).mpr (by simpa using hgv)
        calc w'.intValuation g * w'.valuation E y
            ≤ WithZero.exp (-1) * w'.valuation E y := mul_le_mul_of_nonneg_right hgv1 zero_le
          _ ≤ 1 := h_at_v
      · calc w'.intValuation g * w'.valuation E y
            ≤ 1 * 1 := mul_le_mul' (w'.intValuation_le_one g) (h_away w' hw')
          _ = 1 := one_mul 1
    exact ⟨by rw [← hg₁E]; exact check_gen g₁ hg₁v, by rw [← hg₂E]; exact check_gen g₂ hg₂v⟩
  · rintro ⟨h1, h2⟩ w'
    rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.coe_unitsOfAdicCompletion_apply, map_mul,
      hval_alg]
    rcases eq_or_ne w' v with rfl | hw'
    · rw [FiniteAdeleRing.ofAdicCompletion_apply_self, hπ_val]
      -- At least one of `g₁, g₂` is not in `v.asIdeal ^ 2`.
      have hnot_both : ¬ (g₁ ∈ w'.asIdeal ^ 2 ∧ g₂ ∈ w'.asIdeal ^ 2) := by
        rintro ⟨h1_sq, h2_sq⟩
        have hle : w'.asIdeal ≤ w'.asIdeal ^ 2 :=
          hv_span.le.trans (Ideal.span_le.mpr (Set.insert_subset h1_sq (Set.singleton_subset_iff.mpr h2_sq)))
        obtain ⟨π₀, hπ₀⟩ := w'.intValuation_exists_uniformizer
        have hπ₀_mem : π₀ ∈ w'.asIdeal := by
          rw [← w'.intValuation_lt_one_iff_mem, hπ₀]
          exact WithZero.exp_lt_one_iff.mpr (by omega)
        have hπ₀_sq : π₀ ∈ w'.asIdeal ^ 2 := hle hπ₀_mem
        have hle2 : w'.intValuation π₀ ≤ WithZero.exp (-(2 : ℤ)) :=
          (w'.intValuation_le_pow_iff_mem π₀ 2).mpr hπ₀_sq
        rw [hπ₀] at hle2
        have := WithZero.exp_le_exp.mp hle2
        omega
      have hex : (∃ g : 𝓞 E, (g = g₁ ∨ g = g₂) ∧ g ∈ w'.asIdeal ∧ g ∉ w'.asIdeal ^ 2) := by
        by_cases h1s : g₁ ∈ w'.asIdeal ^ 2
        · exact ⟨g₂, Or.inr rfl, hg₂v, fun h2s ↦ hnot_both ⟨h1s, h2s⟩⟩
        · exact ⟨g₁, Or.inl rfl, hg₁v, h1s⟩
      obtain ⟨g, hgg, hgv, hgv2⟩ := hex
      have hg0 : g ≠ 0 := fun h0 ↦ hgv2 (h0 ▸ Ideal.zero_mem _)
      have hval_ne0 : w'.intValuation g ≠ 0 := w'.intValuation_ne_zero' ⟨g, mem_nonZeroDivisors_of_ne_zero hg0⟩
      set k : ℤ := WithZero.log (w'.intValuation g)
      have hk : WithZero.exp k = w'.intValuation g := WithZero.exp_log hval_ne0
      have hk1 : w'.intValuation g ≤ WithZero.exp (-(1 : ℤ)) :=
        (w'.intValuation_le_pow_iff_mem g 1).mpr (by simpa using hgv)
      have hk2 : ¬ w'.intValuation g ≤ WithZero.exp (-(2 : ℤ)) :=
        (w'.intValuation_le_pow_iff_mem g 2).not.mpr hgv2
      rw [← hk, WithZero.exp_le_exp] at hk1 hk2
      have hkeq : k = -1 := by omega
      have hg_exp : w'.intValuation g = WithZero.exp (-1) := by rw [← hk, hkeq]
      rw [← hg_exp, ← w'.valuation_of_algebraMap (K := E), ← map_mul]
      rcases hgg with rfl | rfl
      · have := h1 w'; rwa [hval_alg, ← hg₁E] at this
      · have := h2 w'; rwa [hval_alg, ← hg₂E] at this
    · rw [FiniteAdeleRing.ofAdicCompletion_apply_of_ne E hw', map_one, one_mul]
      -- Since `w' ≠ v` and `v.asIdeal` is maximal, at least one of `g₁, g₂` is outside `w'.asIdeal`.
      have hnot_both : ¬ (g₁ ∈ w'.asIdeal ∧ g₂ ∈ w'.asIdeal) := by
        rintro ⟨h1w, h2w⟩
        have hle : v.asIdeal ≤ w'.asIdeal := by
          rw [hv_span]
          exact Ideal.span_le.mpr (Set.insert_subset h1w (Set.singleton_subset_iff.mpr h2w))
        exact hw' (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w'.isPrime.ne_top hle).symm)
      by_cases h1w : g₁ ∈ w'.asIdeal
      · have h2w : g₂ ∉ w'.asIdeal := fun h ↦ hnot_both ⟨h1w, h⟩
        have hv1 : w'.valuation E (algebraMap (𝓞 E) E g₂) = 1 := by
          rw [w'.valuation_of_algebraMap]
          exact w'.intValuation_eq_one_iff.mpr h2w
        have := h2 w'
        rwa [hval_alg, ← hg₂E, map_mul, hv1, one_mul] at this
      · have hv1 : w'.valuation E (algebraMap (𝓞 E) E g₁) = 1 := by
          rw [w'.valuation_of_algebraMap]
          exact w'.intValuation_eq_one_iff.mpr h1w
        have := h1 w'
        rwa [hval_alg, ← hg₁E, map_mul, hv1, one_mul] at this

/-- **Ray-class idele decomposition at a Chebotarev prime `v` prime to `N`.** -/
theorem rayClass_idele_decomposition {E : Type} [Field E] [NumberField E]
    (F : Type*) [Field F] [NumberField F] [Algebra E F]
    (N : ℕ) [NeZero N]
    (τ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
    (s : (FiniteAdeleRing ℤ ℚ ⊗[ℚ] E)ˣ)
    (hs : (QuotientGroup.mk (τ : Field.absoluteGaloisGroup E) :
        Field.absoluteGaloisGroupAbelianization E) = TauCetiBridge.finiteArtinMap E s)
    (σF : F ≃ₐ[E] F)
    (f_RF : rayClassField (Modulus.spanNat E N) →ₐ[E] F)
    (hf_RF : ∀ y : rayClassField (Modulus.spanNat E N),
      f_RF ((rayClassField (Modulus.spanNat E N)).val.restrictNormalHom
        (absoluteGaloisGroupRestrictEquiv E τ) y) = σF (f_RF y))
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal]
    (hfr : IsArithFrobAt (𝓞 E) σF w.asIdeal)
    {p : ℕ} (hp : p.Prime) (hpv : (p : 𝓞 E) ∈ v.asIdeal) (hNp : ¬ p ∣ N) :
    ∃ (π_v : (v.adicCompletion E)ˣ) (k : Eˣ) (x_u : IdeleGroup (𝓞 E) E),
      IsUniformizer (v.adicCompletion E) π_v ∧
      x_u ∈ ideleCongruenceSubgroup (Modulus.spanNat E N) ∧
      Units.map (finiteAdeleTensorHom E).toRingHom.toMonoidHom s *
          FiniteAdeleRing.unitsOfAdicCompletion E v π_v =
        FiniteAdeleRing.unitEmbedding (𝓞 E) E k * IdeleGroup.toFiniteIdele (𝓞 E) E x_u := by
  let 𝔪 := Modulus.spanNat E N
  let L := rayClassField 𝔪
  -- `v` is prime to `𝔪 = spanNat E N` because `(p : 𝓞 E) ∈ v.asIdeal` and `¬ p ∣ N`.
  have hv_not_supp : v ∉ 𝔪.support := by
    intro hv_supp
    have hdvd : v.asIdeal ∣ Ideal.span {(N : 𝓞 E)} := by
      simpa [𝔪] using (𝔪.mem_support_iff v).mp hv_supp
    have hNv : (N : 𝓞 E) ∈ v.asIdeal := Ideal.dvd_span_singleton.mp hdvd
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
      (Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr (by exact_mod_cast hNp)
    obtain ⟨u, z, huz⟩ := hcop
    have h1_mem : (1 : 𝓞 E) ∈ v.asIdeal := by
      have huz' : (u : 𝓞 E) * (p : 𝓞 E) + (z : 𝓞 E) * (N : 𝓞 E) = 1 := by exact_mod_cast huz
      rw [← huz']
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpv) (v.asIdeal.mul_mem_left _ hNv)
    exact v.isPrime.ne_top (v.asIdeal.eq_top_iff_one.mpr h1_mem)
  have hv_cop : 𝔪.IsCoprimeTo v.asIdeal := by
    refine Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun v' hv' hdvd ↦ hv_not_supp ?_⟩
    have hv_eq : v' = v :=
      HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm
    rwa [← hv_eq]
  let I : integralIdealsPrimeTo 𝔪 := ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hv_cop⟩
  -- Pull `w.asIdeal` back along `𝓞 L → 𝓞 F` induced by `f_RF : L →ₐ[E] F`.
  let f_int : 𝓞 L →+* 𝓞 F :=
    { toFun := fun x ↦ ⟨f_RF (x : L), (RingOfIntegers.isIntegral_coe x).map f_RF⟩
      map_one' := Subtype.ext (map_one f_RF)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f_RF (x : L) (y : L))
      map_zero' := Subtype.ext (map_zero f_RF)
      map_add' := fun x y ↦ Subtype.ext (map_add f_RF (x : L) (y : L)) }
  have hf_int_comm : ∀ e : 𝓞 E, f_int (algebraMap (𝓞 E) (𝓞 L) e) = algebraMap (𝓞 E) (𝓞 F) e := by
    intro e
    apply Subtype.ext
    change f_RF (algebraMap (𝓞 E) L e) = algebraMap (𝓞 E) F e
    rw [IsScalarTower.algebraMap_apply (𝓞 E) E L, f_RF.commutes,
      ← IsScalarTower.algebraMap_apply (𝓞 E) E F]
  let Q : Ideal (𝓞 L) := w.asIdeal.comap f_int
  have : Q.IsPrime := Ideal.IsPrime.comap f_int
  have hQ_under : Q.under (𝓞 E) = v.asIdeal := by
    ext e
    simp only [Q, Ideal.mem_comap, hf_int_comm]
    rw [w.asIdeal.over_def v.asIdeal]
    rfl
  have : Q.LiesOver v.asIdeal := ⟨hQ_under.symm⟩
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  have : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hQ_ne_bot
  have : Algebra.IsUnramifiedAt (𝓞 E) Q :=
    (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAt_of_integralIdealsPrimeTo I Q
  -- Restrict `IsArithFrobAt` from `σF` at `w.asIdeal` to `σL` at `Q`.
  let σL := L.val.restrictNormalHom (absoluteGaloisGroupRestrictEquiv E τ)
  have hfrL : IsArithFrobAt (𝓞 E) σL Q := by
    intro x
    change f_int (σL • x - x ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E))) ∈ w.asIdeal
    have hsmul : f_int (σL • x) = σF • f_int x := by
      apply Subtype.ext
      change f_RF (σL (x : L)) = σF (f_RF (x : L))
      exact hf_RF (x : L)
    rw [map_sub, map_pow, hsmul, hQ_under, w.asIdeal.over_def v.asIdeal]
    exact hfr (f_int x)
  -- Apply `CMRayClass.rayClassQuotient_eq_inv_idealClass` and `mul_ofAdicCompletion_mem_raySubgroup`.
  have hs_fin : (QuotientGroup.mk (τ : Field.absoluteGaloisGroup E) :
      Field.absoluteGaloisGroupAbelianization E) =
      finiteIdeleArtinMap E (Units.map (finiteAdeleTensorHom E).toRingHom.toMonoidHom s) := by
    rw [TauCetiBridge.finiteArtinMap, MonoidHom.comp_apply] at hs
    exact hs
  revert hs_fin
  generalize Units.map (finiteAdeleTensorHom E).toRingHom.toMonoidHom s = a_fin
  intro hs_fin
  have hinj : Function.Injective (rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪)) :=
    (rayClassArtinEquiv 𝔪).injective
  have hrc := rayClassQuotient_eq_inv_idealClass (isAdmissibleModulus_rayClassField 𝔪) hinj
    L.val a_fin hs_fin I Q hfrL
  rw [idealClass_apply] at hrc
  obtain ⟨π_v, hπ_v⟩ := exists_isUniformizer (v.adicCompletion E)
  let I_frac : idealsPrimeTo 𝔪 := NumberFieldArithmetic.integralIdealsAwayHom E 𝔪.support I
  have hI_coe : ((I_frac : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) =
      (v.asIdeal : FractionalIdeal (𝓞 E)⁰ E) := by
    exact NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support I
  have hmem_ray := mul_ofAdicCompletion_mem_raySubgroup
    (IdeleGroup.ofFiniteIdele (𝓞 E) E a_fin : IdeleClassGroup (𝓞 E) E) hπ_v I_frac hI_coe hrc
  have hprod_mk :
      (IdeleGroup.ofFiniteIdele (𝓞 E) E a_fin : IdeleClassGroup (𝓞 E) E) *
        IdeleClassGroup.ofAdicCompletion (𝓞 E) E v π_v =
      ((IdeleGroup.ofFiniteIdele (𝓞 E) E a_fin *
          IdeleGroup.ofAdicCompletion (𝓞 E) E v π_v : IdeleGroup (𝓞 E) E) :
        IdeleClassGroup (𝓞 E) E) := by
    change (IdeleGroup.ofFiniteIdele (𝓞 E) E a_fin : IdeleClassGroup (𝓞 E) E) *
        (IdeleGroup.ofAdicCompletion (𝓞 E) E v π_v : IdeleClassGroup (𝓞 E) E) = _
    rw [← QuotientGroup.mk_mul]
  rw [hprod_mk, mk_mem_raySubgroup_iff, Subgroup.mem_sup] at hmem_ray
  obtain ⟨x_u, hx_u, y_p, hy_p, hxy⟩ := hmem_ray
  obtain ⟨k, rfl⟩ := hy_p
  refine ⟨π_v, k, x_u, hπ_v, hx_u, ?_⟩
  have hfin := congrArg (IdeleGroup.toFiniteIdele (𝓞 E) E) hxy
  rw [map_mul, map_mul, IdeleGroup.toFiniteIdele_unitEmbedding,
    IdeleGroup.toFiniteIdele_ofFiniteIdele, IdeleGroup.toFiniteIdele_ofAdicCompletion,
    mul_comm] at hfin
  exact hfin.symm

end VasiuICM.TauCetiBridge.FrobeniusPlace

#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.frobenius_exists_with_place
#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.v_asIdeal_eq_span
#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.unitsOfAdicCompletion_mul_mem_integralAdeles_iff
#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.rayClass_idele_decomposition
