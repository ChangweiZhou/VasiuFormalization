import RequestProject.Bridge.CMDecompositionFrob

/-!
# `μ ∘ σ = a + e φ` on prime-to-`p` torsion of a curve over a number field (CM-4e, global)

Let `F/E` be an extension of number fields, `w | v` finite places with `F_w / E_v` Galois and
unramified and `# 𝓀[E_v] = p`, and `σ ∈ Gal(F/E)` an arithmetic Frobenius at `w`. For a curve `W`
over `F` minimal with good reduction at `w`, an endomorphism `φ` with `φ² - b φ + c = 0`
generating `𝓞 E'`, and an isogeny `μ : σW → W` of degree prime to `p`, there are integers `a, e`
with `N(a + e θ) = p deg μ`, `a + e θ` in the prime of `φ` at `w`, and `μ (σ Q) = a Q + e φ Q`
for every `F`-point `Q` of order prime to `p`. This is `SigmaLocal.exists_mu_sigma_eq_local` on
the completion `F_w`, with the decomposition-group extension of `σ`.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing IsDedekindDomain NumberField WeierstrassCurve TauCeti TauCeti.Isogeny
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel WithZero

namespace VasiuICM.TauCetiBridge.SigmaGlobal

local notation "𝒪N" => _root_.NumberField.RingOfIntegers

theorem cast_mapAlong' {k k' : Type*} [Field k] [Field k'] [DecidableEq k] [DecidableEq k']
    (E : WeierstrassCurve k) {f g : k →+* k'} (h : f = g) (Q : E.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve k' ↦ E.toAffine.Point)
        (congrArg (fun f ↦ E.map f) h) (Q.mapAlong f f.injective) = Q.mapAlong g g.injective := by
  subst h; rfl

theorem exists_mu_sigma_eq_global {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
    [Algebra E F] (v : HeightOneSpectrum (𝒪N E)) (w : HeightOneSpectrum (𝒪N F))
    [w.asIdeal.LiesOver v.asIdeal]
    [IsGalois (v.adicCompletion E) (w.adicCompletion F)]
    [TauCeti.IsUnramified (v.adicCompletion E) (w.adicCompletion F)]
    {σ : F ≃ₐ[E] F} (hσ : IsArithFrobAt (𝒪N E) σ w.asIdeal)
    {p : ℕ} [Fact p.Prime] (hq : Nat.card 𝓀[v.adicCompletion E] = p)
    [DecidableEq F] [DecidableEq (w.adicCompletion F)] [DecidableEq 𝓀[w.adicCompletion F]]
    (W : WeierstrassCurve F) [W.IsElliptic] [(W.map (σ : F →+* F)).IsElliptic]
    [IsMinimal 𝒪[w.adicCompletion F] (W⁄(w.adicCompletion F))]
    [(integralModel 𝒪[w.adicCompletion F] (W⁄(w.adicCompletion F))).IsElliptic]
    [IsMinimal 𝒪[w.adicCompletion F] ((W⁄(w.adicCompletion F)).map
      (DecompositionFrob.σw v w ⟨σ, hσ.mem_stabilizer⟩ : w.adicCompletion F →+* w.adicCompletion F))]
    [(integralModel 𝒪[w.adicCompletion F] ((W⁄(w.adicCompletion F)).map
      (DecompositionFrob.σw v w ⟨σ, hσ.mem_stabilizer⟩ :
        w.adicCompletion F →+* w.adicCompletion F))).IsElliptic]
    {E' : Type*} [Field E'] [NumberField E']
    (hE : Module.finrank ℚ E' = 2) (pb : PowerBasis ℤ (𝓞 E')) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hθ : pb.gen ^ 2 - b * pb.gen + c = 0)
    (hc : ¬ (p : ℤ) ∣ c) (h2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b) (r : ℤ)
    (hr : (p : ℤ) ∣ r ^ 2 - b * r + c) (hd : ¬ (p : ℤ) ∣ 2 * r - b)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0)
    (μ : Hom (W.map (σ : F →+* F)).toAffine W.toAffine) (hμ : ¬ p ∣ μ.degree) :
    ∃ a e : ℤ, a ^ 2 + a * b * e + c * e ^ 2 = p * μ.degree ∧
      (∀ a0 : 𝒪[w.adicCompletion F],
        (a0 : w.adicCompletion F) = algebraMap F _ (diffCoeff φ) →
        ((a : 𝓀[w.adicCompletion F]) + e * IsLocalRing.residue 𝒪[w.adicCompletion F] a0 = 0)) ∧
      ∀ (Q : W.toAffine.Point) (n : ℕ), ¬ p ∣ n → n • Q = 0 →
      μ.pointMap (Q.mapAlong (σ : F →+* F) (σ : F →+* F).injective) = a • Q + e • φ.pointMap Q := by
  classical
  set K := w.adicCompletion F
  set σK := DecompositionFrob.σw v w ⟨σ, hσ.mem_stabilizer⟩ with hσKdef
  have hσv := DecompositionFrob.valuation_σw v w ⟨σ, hσ.mem_stabilizer⟩
  have hfrob := DecompositionFrob.σbar_σw_eq_pow v w hσ
  rw [hq] at hfrob
  -- characteristic of the residue field
  let _ : Fintype 𝓀[v.adicCompletion E] := Fintype.ofFinite _
  haveI : CharP 𝓀[v.adicCompletion E] p :=
    charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact hq)
  haveI : CharP 𝓀[K] p :=
    charP_of_injective_algebraMap (algebraMap 𝓀[v.adicCompletion E] 𝓀[K]).injective p
  have hint : ∀ z : ℤ, ((z : 𝓀[K]) = 0 ↔ (p : ℤ) ∣ z) := fun z ↦ CharP.intCast_eq_zero_iff _ p z
  have hring : (σK : K →+* K).comp (algebraMap F K) = (algebraMap F K).comp (σ : F →+* F) :=
    RingHom.ext fun x ↦ DecompositionFrob.σw_algebraMap v w ⟨σ, hσ.mem_stabilizer⟩ x
  have hcurve : (W.map (σ : F →+* F))⁄K = (W⁄K).map (σK : K →+* K) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map, hring]
  haveI : ((W.map (σ : F →+* F))⁄K).IsElliptic := inferInstance
  haveI : ((W⁄K).map (σK : K →+* K)).IsElliptic := inferInstance
  let μK : Hom ((W⁄K).map (σK : K →+* K)).toAffine (W⁄K).toAffine :=
    ReductionTower.castHom₂ hcurve rfl (μ.map (algebraMap F K))
  have hμne : μ ≠ 0 := by
    rintro rfl; apply hμ; rw [Hom.degree_zero]; exact dvd_zero p
  have hμK0 : μK ≠ 0 := by
    intro h0
    have h1 : (μK).degree = μ.degree :=
      (KillsOmega.degree_castHom₂ _ _ _).trans (Hom.degree_map _ _)
    rw [h0, Hom.degree_zero] at h1
    exact hμ (h1 ▸ dvd_zero p)
  obtain ⟨μI, hμI⟩ := (Hom.eq_zero_or_exists_ofIsogeny μK).resolve_left hμK0
  have hdegI : μI.degree = μ.degree := by
    rw [← Hom.degree_ofIsogeny, ← hμI]
    exact (KillsOmega.degree_castHom₂ _ _ _).trans (Hom.degree_map _ _)
  have hnat : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓀[K]) ≠ 0 := fun n hn h0 ↦
    hn ((CharP.cast_eq_zero_iff 𝓀[K] p n).1 h0)
  obtain ⟨a, e, hN, hres, hpt⟩ := SigmaLocal.exists_mu_sigma_eq_local (W⁄K) σK hσv hfrob hE pb
    hdisc hθ (hnat _ (by
      intro h; exact hc (Int.natCast_dvd.2 h)))
    (by
      have := hnat 2 (fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h))
      exact_mod_cast this)
    (fun h ↦ hb ((hint b).1 h)) r ((hint _).2 hr) (fun h ↦ hd ((hint _).1 h))
    (φ.map (algebraMap F K)) (TauCeti.VeluPointMap.map_quadratic_relation hφ _) μI
    (by rw [hdegI]; exact hnat _ hμ)
  refine ⟨a, e, by rw [hN, hdegI], fun a0 ha0 ↦ hres a0
    (ha0.trans (VasiuICM.CMReducedLocal.diffCoeff_map _ φ).symm), fun Q n hn hQ ↦ ?_⟩
  apply WeierstrassCurve.Affine.Point.mapAlong_injective (algebraMap F K) (algebraMap F K).injective
  have hQK : n • (Q.mapAlong (algebraMap F K) (algebraMap F K).injective) = 0 := by
    rw [← WeierstrassCurve.Affine.Point.mapAlongHom_apply, ← map_nsmul, hQ, map_zero]
  have key := hpt _ n (hnat n hn) hQK
  have hP : (Q.mapAlong (algebraMap F K) (algebraMap F K).injective).mapAlong (σK : K →+* K)
      (σK : K →+* K).injective =
      AddEquiv.cast (M := fun E : WeierstrassCurve K ↦ E.toAffine.Point) hcurve
        ((Q.mapAlong (σ : F →+* F) (σ : F →+* F).injective).mapAlong (algebraMap F K)
          (algebraMap F K).injective) := by
    rw [WeierstrassCurve.Affine.Point.mapAlong_mapAlong,
      WeierstrassCurve.Affine.Point.mapAlong_mapAlong]
    exact (cast_mapAlong' W hring.symm Q).symm
  have hR : a • Q.mapAlong (algebraMap F K) (algebraMap F K).injective +
      e • (φ.map (algebraMap F K)).pointMap (Q.mapAlong (algebraMap F K) (algebraMap F K).injective) =
      (a • Q + e • φ.pointMap Q).mapAlong (algebraMap F K) (algebraMap F K).injective := by
    rw [Hom.pointMap_map, ← WeierstrassCurve.Affine.Point.mapAlongHom_apply,
      ← WeierstrassCurve.Affine.Point.mapAlongHom_apply,
      ← WeierstrassCurve.Affine.Point.mapAlongHom_apply, map_add, map_zsmul, map_zsmul]
  refine Eq.trans ?_ (key.trans hR)
  rw [← hμI]
  refine Eq.trans ?_ (congrArg μK.pointMap hP).symm
  refine Eq.trans ?_ (ReductionTower.castHom₂_pointMap hcurve rfl _ _).symm
  exact (Hom.pointMap_map μ (algebraMap F K) _).symm

end VasiuICM.TauCetiBridge.SigmaGlobal
