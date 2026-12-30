import RequestProject.Bridge.PaperLibVeluIsogeny

/-!
# The equation `μ (σ P) = [β] P` from its reduction (CM-4e (c), point level)

Over a local field, if `σ P` reduces to the relative Frobenius of the reduction of `P`, `μ` and
`[β]` reduce compatibly at the relevant points, and `μ̃ ∘ F = β̃`, then `μ (σ P) = [β] P` for
every `P` of order prime to `p`, by injectivity of reduction on prime-to-`p` torsion.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny

namespace VasiuICM.TauCetiBridge.SigmaEquation

theorem mu_sigma_eq {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    [IsMinimal 𝒪[K] W'] [(integralModel 𝒪[K] W').IsElliptic]
    [(W.reduction 𝒪[K]).IsElliptic] [(W'.reduction 𝒪[K]).IsElliptic]
    (μ : Hom W'.toAffine W.toAffine)
    (μr : Hom (W'.reduction 𝒪[K]).toAffine (W.reduction 𝒪[K]).toAffine)
    (β : Hom W.toAffine W.toAffine)
    (βr : Hom (W.reduction 𝒪[K]).toAffine (W.reduction 𝒪[K]).toAffine)
    (Fr : Hom (W.reduction 𝒪[K]).toAffine (W'.reduction 𝒪[K]).toAffine)
    (hcomp : μr.comp Fr = βr) {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0)
    (P : W.toAffine.Point) (Q : W'.toAffine.Point) (hP : n • P = 0) (hQ : n • Q = 0)
    (hs : WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q =
      Fr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) P))
    (hμ : WeierstrassCurve.Affine.Point.reductionHom (valuation K) (μ.pointMap Q) =
      μr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q))
    (hβ : WeierstrassCurve.Affine.Point.reductionHom (valuation K) (β.pointMap P) =
      βr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) P)) :
    μ.pointMap Q = β.pointMap P := by
  refine VasiuICM.PaperLibVelu.reductionHom_inj_on_torsion W hn ?_ ?_ ?_
  · rw [← Hom.pointMapHom_apply, ← map_nsmul, hQ, map_zero]
  · rw [← Hom.pointMapHom_apply, ← map_nsmul, hP, map_zero]
  · rw [hμ, hs, hβ, ← hcomp]
    exact (Hom.comp_pointMap μr Fr _).symm

end VasiuICM.TauCetiBridge.SigmaEquation
