import RequestProject.Bridge.CMSigmaEquation
import RequestProject.Bridge.CMActionOfGenerator

/-!
# `μ ∘ σ = a + b ψ` on base points, at one local field (CM-4e (b)-(c))

At a local field `K` with finite residue field of characteristic `p`, given the reductions of
`ψ = ι(θ)` and `μ` and a lift `s` of the relative Frobenius `F`, all compatible with reduction on
a set `S` of points, the endomorphism `μ̃ ∘ F` of the ordinary reduction is `a + b ψ̃` for some
integers `a, b` (CM action of `𝓞 E` onto `End`), hence `μ (s Q) = a Q + b ψ Q` on prime-to-`p`
torsion points of `S`.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny NumberField Polynomial

namespace VasiuICM.TauCetiBridge.SigmaLevel

theorem exists_int_add_mul_gen {E : Type*} [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) (pb : PowerBasis ℤ (𝓞 E)) (x : 𝓞 E) :
    ∃ a b : ℤ, x = a + b * pb.gen := by
  obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval x
  have hdim : pb.dim = 2 := by rw [← pb.finrank, RingOfIntegers.rank, hE]
  have h1 : f.natDegree ≤ 1 := by omega
  refine ⟨f.coeff 0, f.coeff 1, ?_⟩
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1]
  simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq]
  simp only [eq_intCast]
  ring

theorem pointMap_lin {k : Type*} [Field k] [DecidableEq k] {V : WeierstrassCurve.Affine k}
    [V.IsElliptic] (a e : ℤ) (ψ : Hom V V) (P : V.Point) :
    (a • (1 : Hom V V) + e • ψ).pointMap P = a • P + e • ψ.pointMap P := by
  rw [Hom.add_pointMap, Hom.zsmul_pointMap, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    [IsMinimal 𝒪[K] W'] [(integralModel 𝒪[K] W').IsElliptic]
    [(W.reduction 𝒪[K]).IsElliptic] [(W'.reduction 𝒪[K]).IsElliptic]

/-- **`μ ∘ σ = a + b ψ` on base points.** -/
theorem exists_mu_sigma_eq {E : Type*} [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) (pb : PowerBasis ℤ (𝓞 E)) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hθ : pb.gen ^ 2 - b * pb.gen + c = 0)
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p] (r : ℤ)
    (hr : ((r ^ 2 - b * r + c : ℤ) : 𝓀[K]) = 0) (hd : ((2 * r - b : ℤ) : 𝓀[K]) ≠ 0)
    (ψ : Hom W.toAffine W.toAffine)
    (ψr : Hom (W.reduction 𝒪[K]).toAffine (W.reduction 𝒪[K]).toAffine)
    (hψr : ψr ^ 2 - b • ψr + c • 1 = 0)
    (μ : Hom W'.toAffine W.toAffine)
    (μr : Hom (W'.reduction 𝒪[K]).toAffine (W.reduction 𝒪[K]).toAffine)
    (Fr : Hom (W.reduction 𝒪[K]).toAffine (W'.reduction 𝒪[K]).toAffine)
    (S : Set W.toAffine.Point) (s : W.toAffine.Point → W'.toAffine.Point)
    (hψc : ∀ Q ∈ S, WeierstrassCurve.Affine.Point.reductionHom (valuation K) (ψ.pointMap Q) =
      ψr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q))
    (hμc : ∀ Q ∈ S, WeierstrassCurve.Affine.Point.reductionHom (valuation K) (μ.pointMap (s Q)) =
      μr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) (s Q)))
    (hsc : ∀ Q ∈ S, WeierstrassCurve.Affine.Point.reductionHom (valuation K) (s Q) =
      Fr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q)) :
    ∃ a e : ℤ, μr.comp Fr = a • (1 : Hom _ _) + e • ψr ∧
      ∀ Q ∈ S, ∀ n : ℕ, (n : 𝓀[K]) ≠ 0 → n • Q = 0 → n • s Q = 0 →
      μ.pointMap (s Q) = a • Q + e • ψ.pointMap Q := by
  have : Finite 𝓀[K] := inferInstance
  obtain ⟨ι, hι, hsurj⟩ := VasiuICM.TauCetiBridge.CMActionGen.exists_cmAction_surjective
    (W := W.reduction 𝒪[K]) hE pb hdisc hθ ψr hψr r hr hd
  obtain ⟨x, hx⟩ := hsurj (μr.comp Fr)
  obtain ⟨a, e, rfl⟩ := exists_int_add_mul_gen hE pb x
  have hιx : ι ((a : 𝓞 E) + e * pb.gen) = a • (1 : Hom _ _) + e • ψr := by
    rw [map_add, map_mul, map_intCast, map_intCast, hι, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  refine ⟨a, e, by rw [← hx, hιx], fun Q hQ n hn hnQ hnsQ ↦ ?_⟩
  have key := VasiuICM.TauCetiBridge.SigmaEquation.mu_sigma_eq W W' μ μr
    (a • (1 : Hom W.toAffine W.toAffine) + e • ψ) (a • (1 : Hom _ _) + e • ψr) Fr
    (by rw [← hx, hιx]) hn Q (s Q) hnQ hnsQ (hsc Q hQ) (hμc Q hQ) (by
      rw [pointMap_lin]
      refine Eq.trans ?_ (pointMap_lin a e ψr _).symm
      rw [map_add, map_zsmul, map_zsmul, hψc Q hQ]
      exact rfl)
  rw [key, pointMap_lin]

end VasiuICM.TauCetiBridge.SigmaLevel
