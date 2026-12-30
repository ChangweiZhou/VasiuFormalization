import RequestProject.Bridge.CMCommonField

/-!
# `μ ∘ σ = a + e φ` on prime-to-`p` torsion over one local field (CM-4e (b)-(c))

Let `K` be a local field whose residue field has characteristic `p`, `W/K` a minimal equation with
good reduction carrying an endomorphism `φ` with `φ² - b φ + c = 0`, generating `𝓞 E`, with `p`
split in `E`, and `σ` an automorphism of `K` lifting the `p`-power Frobenius. For every isogeny
`μ : σW → W` of degree prime to `p` there are integers `a, e` with `μ (σ Q) = a Q + e φ Q` for every
`K`-point `Q` of order prime to `p`. The reductions of `φ`, `μ` and `σ` are compared on a common
unramified extension.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny NumberField

namespace VasiuICM.TauCetiBridge.SigmaLocal

open CommonField

theorem exists_mu_sigma_eq_local.{u} {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (σ : K ≃+* K) (hσ : ∀ x, valuation K (σ x) = valuation K x)
    [(W.map (σ : K →+* K)).IsElliptic] [IsMinimal 𝒪[K] (W.map (σ : K →+* K))]
    [(integralModel 𝒪[K] (W.map (σ : K →+* K))).IsElliptic]
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    (hfrob : ∀ x, ReductionAut.σbar (valuation K) σ hσ x = x ^ p)
    {E : Type*} [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) (pb : PowerBasis ℤ (𝓞 E)) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hθ : pb.gen ^ 2 - b * pb.gen + c = 0)
    (hc : (c.natAbs : 𝓀[K]) ≠ 0) (h2k : (2 : 𝓀[K]) ≠ 0) (r : ℤ)
    (hr : ((r ^ 2 - b * r + c : ℤ) : 𝓀[K]) = 0) (hd : ((2 * r - b : ℤ) : 𝓀[K]) ≠ 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0)
    (μ : Isogeny (W.map (σ : K →+* K)).toAffine W.toAffine) (hμ : (μ.degree : 𝓀[K]) ≠ 0) :
    ∃ a e : ℤ, ∀ (Q : W.toAffine.Point) (n : ℕ), (n : 𝓀[K]) ≠ 0 → n • Q = 0 →
      (Hom.ofIsogeny μ).pointMap (Q.mapAlong (σ : K →+* K) (σ : K →+* K).injective) =
        a • Q + e • φ.pointMap Q := by
  classical
  obtain ⟨L, _, _, _, _, _, _, _, _, _, L', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ψ', ψr, hψ', hψq, hψc, -⟩ := VasiuICM.PaperLibVelu.exists_reduced_endomorphism_compat W hdisc hc h2k φ hφ
  let μH : Hom (((W.map (σ : K →+* K))⁄L)⁄L').toAffine ((W⁄L)⁄L').toAffine :=
    ((Hom.ofIsogeny μ).map (algebraMap K L)).map (algebraMap L L')
  have hμ0 : (Hom.ofIsogeny μ) ≠ 0 := by
    intro h0
    apply hμ
    rw [← Hom.degree_ofIsogeny μ, h0]
    simp
  have hμH0 : μH ≠ 0 := fun h ↦ hμ0 ((Hom.map_eq_zero_iff _ _).1 ((Hom.map_eq_zero_iff _ _).1 h))
  obtain ⟨ψμ, hψμ⟩ := (Hom.eq_zero_or_exists_ofIsogeny μH).resolve_left hμH0
  have hdeg : ψμ.degree = μ.degree := by
    rw [← Hom.degree_ofIsogeny, ← hψμ]
    exact (Hom.degree_map _ _).trans ((Hom.degree_map _ _).trans (Hom.degree_ofIsogeny μ))
  have hN : (μ.degree : 𝓀[L']) ≠ 0 := by
    rw [← map_natCast (algebraMap 𝓀[L] 𝓀[L']), ← map_natCast (algebraMap 𝓀[K] 𝓀[L])]
    exact (map_ne_zero_iff _ (algebraMap 𝓀[L] 𝓀[L']).injective).2
      ((map_ne_zero_iff _ (algebraMap 𝓀[K] 𝓀[L]).injective).2 hμ)
  obtain ⟨M, _, _, _, _, _, _, _, _, _, M', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    μ', μr, hμ', hμrdeg, hμc⟩ := VasiuICM.PaperLibVelu.exists_reduced_isogeny (((W.map (σ : K →+* K))⁄L)⁄L') ((W⁄L)⁄L') hN ψμ hdeg
  -- the common field `M'` and the two curves over it
  let X0 := (W⁄L)⁄L'
  let Y0 := ((W.map (σ : K →+* K))⁄L)⁄L'
  let fW : W.toAffine.Point →+ ((X0⁄M)⁄M').toAffine.Point :=
    (lift2Hom (L := M) (L' := M') X0).comp (lift2Hom (L := L) (L' := L') W)
  let fS : (W.map (σ : K →+* K)).toAffine.Point →+ ((Y0⁄M)⁄M').toAffine.Point :=
    (lift2Hom (L := M) (L' := M') Y0).comp (lift2Hom (L := L) (L' := L') (W.map (σ : K →+* K)))
  let sK : W.toAffine.Point →+ (W.map (σ : K →+* K)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.mapAlongHom (σ : K →+* K) (σ : K →+* K).injective
  have hfW : Function.Injective fW :=
    (lift2_injective (L := M) (L' := M') X0).comp (lift2_injective (L := L) (L' := L') W)
  -- residue fields
  let f4 : 𝓀[K] →+* 𝓀[M'] := (algebraMap 𝓀[M] 𝓀[M']).comp ((algebraMap 𝓀[L'] 𝓀[M]).comp
    ((algebraMap 𝓀[L] 𝓀[L']).comp (algebraMap 𝓀[K] 𝓀[L])))
  have hf4 : Function.Injective f4 := f4.injective
  have hf2 : Function.Injective ((algebraMap 𝓀[L] 𝓀[L']).comp (algebraMap 𝓀[K] 𝓀[L])) :=
    RingHom.injective _
  haveI : CharP 𝓀[M'] p := charP_of_injective_ringHom hf4 p
  have hnat : ∀ n : ℕ, (n : 𝓀[K]) ≠ 0 → (n : 𝓀[M']) ≠ 0 := fun n hn ↦ by
    rw [← map_natCast f4]; exact (map_ne_zero_iff _ hf4).2 hn
  have hnat2 : ∀ n : ℕ, (n : 𝓀[K]) ≠ 0 → (n : 𝓀[L']) ≠ 0 := fun n hn ↦ by
    rw [← map_natCast ((algebraMap 𝓀[L] 𝓀[L']).comp (algebraMap 𝓀[K] 𝓀[L]))]
    exact (map_ne_zero_iff _ hf2).2 hn
  have hrT : ((r ^ 2 - b * r + c : ℤ) : 𝓀[M']) = 0 := by rw [← map_intCast f4, hr, map_zero]
  have hdT : ((2 * r - b : ℤ) : 𝓀[M']) ≠ 0 := by
    rw [← map_intCast f4]; exact (map_ne_zero_iff _ hf4).2 hd
  have htor2 : ∀ (Q : W.toAffine.Point) (n : ℕ), n • Q = 0 →
      n • lift2 (L := L) (L' := L') W Q = 0 := fun Q n hQ ↦ by
    rw [← lift2Hom_apply, ← map_nsmul, hQ, map_zero]
  have htorS : ∀ (Q : W.toAffine.Point) (n : ℕ), n • Q = 0 → n • fS (sK Q) = 0 :=
    fun Q n hQ ↦ by rw [← map_nsmul, ← map_nsmul, hQ, map_zero, map_zero]
  have htorW : ∀ (Q : W.toAffine.Point) (n : ℕ), n • Q = 0 → n • fW Q = 0 :=
    fun Q n hQ ↦ by rw [← map_nsmul, hQ, map_zero]
  -- compatibilities on the common field
  let ψT : Hom ((X0⁄M)⁄M').toAffine ((X0⁄M)⁄M').toAffine :=
    (ψ'.map (algebraMap L' M)).map (algebraMap M M')
  have hψT : ∀ (Q : W.toAffine.Point) (n : ℕ), (n : 𝓀[K]) ≠ 0 → n • Q = 0 →
      WeierstrassCurve.Affine.Point.reductionHom (valuation M') (ψT.pointMap (fW Q)) =
        (up2 (L := M) (L' := M') X0 X0 ψr).pointMap
          (WeierstrassCurve.Affine.Point.reductionHom (valuation M') (fW Q)) := by
    intro Q n hn hQ
    have h1 := hψc (lift2 (L := L) (L' := L') W Q) n (hnat2 n hn) (htor2 Q n hQ)
    have h2 := compat_up2 (L := M) (L' := M') X0 X0 ψr _ _ h1
    have h3 := pointMap_lift2 (L := M) (L' := M') X0 X0 ψ' (lift2 (L := L) (L' := L') W Q)
    exact (congrArg _ h3).trans h2
  let FT := up2 (L := M) (L' := M') X0 Y0
    (up2 (L := L) (L' := L') W (W.map (σ : K →+* K)) (frobRed σ hσ W p hfrob))
  have hFT : ∀ Q : W.toAffine.Point,
      WeierstrassCurve.Affine.Point.reductionHom (valuation M') (fS (sK Q)) =
        FT.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation M') (fW Q)) := by
    intro Q
    have h1 := frobRed_compat σ hσ W p hfrob Q
    have h2 := compat_up2 (L := L) (L' := L') W (W.map (σ : K →+* K)) _ _ _ h1
    exact compat_up2 (L := M) (L' := M') X0 Y0 _ _ _ h2
  have hμT : ∀ (Q : W.toAffine.Point) (n : ℕ), (n : 𝓀[K]) ≠ 0 → n • Q = 0 →
      WeierstrassCurve.Affine.Point.reductionHom (valuation M') (μ'.pointMap (fS (sK Q))) =
        μr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation M') (fS (sK Q))) :=
    fun Q n hn hQ ↦ hμc _ n (hnat n hn) (htorS Q n hQ)
  -- the set of lifted base points and the lift of `σ` on it
  let S : Set ((X0⁄M)⁄M').toAffine.Point :=
    {P | ∃ (Q : W.toAffine.Point) (n : ℕ), (n : 𝓀[K]) ≠ 0 ∧ n • Q = 0 ∧ P = fW Q}
  let s : ((X0⁄M)⁄M').toAffine.Point → ((Y0⁄M)⁄M').toAffine.Point := fun P ↦
    if h : ∃ Q, fW Q = P then fS (sK h.choose) else 0
  have hs : ∀ Q, s (fW Q) = fS (sK Q) := fun Q ↦ by
    have h : ∃ Q', fW Q' = fW Q := ⟨Q, rfl⟩
    simp only [s, dif_pos h]
    rw [hfW h.choose_spec]
  obtain ⟨a, e, hcompT, hae⟩ := SigmaLevel.exists_mu_sigma_eq ((X0⁄M)⁄M') ((Y0⁄M)⁄M') hE pb hdisc hθ r
    hrT hdT ψT (up2 (L := M) (L' := M') X0 X0 ψr) (up2_quadratic (L := M) (L' := M') X0 hψq)
    μ' μr FT S s
    (by rintro _ ⟨Q, n, hn, hQ, rfl⟩; exact hψT Q n hn hQ)
    (by rintro _ ⟨Q, n, hn, hQ, rfl⟩; rw [hs]; exact hμT Q n hn hQ)
    (by rintro _ ⟨Q, n, hn, hQ, rfl⟩; rw [hs]; exact hFT Q)
  refine ⟨a, e, fun Q n hn hQ ↦ hfW ?_⟩
  have key := hae (fW Q) ⟨Q, n, hn, hQ, rfl⟩ n (hnat n hn) (htorW Q n hQ)
    (by rw [hs]; exact htorS Q n hQ)
  rw [hs] at key
  have hL : μ'.pointMap (fS (sK Q)) = fW ((Hom.ofIsogeny μ).pointMap (sK Q)) := by
    rw [hμ', ← hψμ, ← Hom.map_map]
    refine (pointMap_lift2 (L := M) (L' := M') Y0 X0 μH _).trans ?_
    exact congrArg _ (pointMap_lift2 (L := L) (L' := L') _ W (Hom.ofIsogeny μ) (sK Q))
  have hR : ψT.pointMap (fW Q) = fW (φ.pointMap Q) := by
    refine (pointMap_lift2 (L := M) (L' := M') X0 X0 ψ' _).trans ?_
    rw [hψ', ← Hom.map_map]
    exact congrArg _ (pointMap_lift2 (L := L) (L' := L') W W φ Q)
  rw [hL, hR] at key
  change fW ((Hom.ofIsogeny μ).pointMap (sK Q)) = _
  rw [key, map_add, map_zsmul, map_zsmul]

end VasiuICM.TauCetiBridge.SigmaLocal
