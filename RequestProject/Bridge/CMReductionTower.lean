import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap

/-!
# Point compatibility of reductions under base change

If a characteristic-zero endomorphism `ψ` of a good-reduction curve over a local field `K` and an
endomorphism `ψ̃` of its reduction satisfy `red (ψ Q) = ψ̃ (red Q)` at a `K`-point `Q`, the same
holds for their base changes to an extension `L / K` at the image of `Q`. So reductions produced
over different towers can be compared on the points rational over the common base.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny

namespace VasiuICM.TauCetiBridge.ReductionTower

variable {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [DecidableEq L] [DecidableEq 𝓀[L]] [Algebra K L] [ValuativeExtension K L]
    (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal 𝒪[K] W]
    [(integralModel 𝒪[K] W).IsElliptic] [(W.reduction 𝒪[K]).IsElliptic]
    [IsMinimal 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
    (hred : (W⁄L).reduction 𝒪[L] = (W.reduction 𝒪[K])⁄𝓀[L])

/-- **Point compatibility is preserved by base change** at points from the base. -/
theorem compat_baseChange (ψ : Hom W.toAffine W.toAffine)
    (ψr : Hom (W.reduction 𝒪[K]).toAffine (W.reduction 𝒪[K]).toAffine)
    (Q : W.toAffine.Point)
    (hQ : WeierstrassCurve.Affine.Point.reductionHom (valuation K) (ψ.pointMap Q) =
      ψr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q)) :
    AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
          ((ψ.map (algebraMap K L)).pointMap (Q.mapAlong (algebraMap K L)
            (algebraMap K L).injective))) =
      (ψr.map (algebraMap 𝓀[K] 𝓀[L])).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hred
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
            (Q.mapAlong (algebraMap K L) (algebraMap K L).injective))) := by
  rw [Hom.pointMap_map, VeluPointMap.reductionHom_mapAlong_eq W hred,
    VeluPointMap.reductionHom_mapAlong_eq W hred, hQ]
  exact (Hom.pointMap_map ψr (algebraMap 𝓀[K] 𝓀[L]) _).symm

end VasiuICM.TauCetiBridge.ReductionTower
