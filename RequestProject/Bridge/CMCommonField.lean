import RequestProject.Bridge.CMReductionTower
import RequestProject.Bridge.CMSigmaLevel
import RequestProject.Bridge.CMFrobeniusReduction

/-!
# Comparing reductions on a common field

Good reduction data are stable under unramified base change, and point compatibility of
reductions at points from the base field carries along any unramified extension.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny

namespace VasiuICM.TauCetiBridge.CommonField

section Instances

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- Good reduction of a minimal equation persists over an unramified extension. -/
instance intEll_baseChange (X : WeierstrassCurve K) [X.IsElliptic] [IsMinimal 𝒪[K] X]
    [hX : (integralModel 𝒪[K] X).IsElliptic] : (integralModel 𝒪[L] (X⁄L)).IsElliptic := by
  have hg : X.HasGoodReduction 𝒪[K] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K] X).2 hX.isUnit
  exact ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] (X⁄L)).1
    ((hasGoodReduction_baseChange_iff 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing X).2 hg)⟩

end Instances

/-- The reduction of a good-reduction equation is elliptic. -/
instance reduction_isElliptic {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (X : WeierstrassCurve K) [IsMinimal 𝒪[K] X]
    [(integralModel 𝒪[K] X).IsElliptic] : (X.reduction 𝒪[K]).IsElliptic := by
  change ((integralModel 𝒪[K] X).map (residue 𝒪[K])).IsElliptic; infer_instance

section Up

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
  [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]
  (X Y : WeierstrassCurve K) [X.IsElliptic] [Y.IsElliptic] [IsMinimal 𝒪[K] X]
  [(integralModel 𝒪[K] X).IsElliptic] [IsMinimal 𝒪[K] Y] [(integralModel 𝒪[K] Y).IsElliptic]

/-- The reduction of the base change is the base change of the reduction. -/
theorem redEq : (X⁄L).reduction 𝒪[L] = (X.reduction 𝒪[K])⁄𝓀[L] :=
  reduction_baseChange 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing X

/-- The base change of a morphism of reductions. -/
noncomputable def up (fr : Hom (X.reduction 𝒪[K]).toAffine (Y.reduction 𝒪[K]).toAffine) :
    Hom ((X⁄L).reduction 𝒪[L]).toAffine ((Y⁄L).reduction 𝒪[L]).toAffine :=
  ReductionTower.mapRed X Y (redEq X) (redEq Y) fr

/-- **Compatibility goes up an unramified extension** at points from the base. -/
theorem compat_up (fr : Hom (X.reduction 𝒪[K]).toAffine (Y.reduction 𝒪[K]).toAffine)
    (Q : X.toAffine.Point) (R : Y.toAffine.Point)
    (hQ : WeierstrassCurve.Affine.Point.reductionHom (valuation K) R =
      fr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q)) :
    WeierstrassCurve.Affine.Point.reductionHom (W := (Y⁄L).toAffine) (valuation L)
        (R.mapAlong (algebraMap K L) (algebraMap K L).injective) =
      (up X Y fr).pointMap
        (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
          ((Q.mapAlong (algebraMap K L) (algebraMap K L).injective : (X⁄L).toAffine.Point))) :=
  ReductionTower.compat_point X Y (redEq X) (redEq Y) fr Q R hQ

theorem up_quadratic {fr : Hom (X.reduction 𝒪[K]).toAffine (X.reduction 𝒪[K]).toAffine}
    {b c : ℤ} (hf : fr ^ 2 - b • fr + c • 1 = 0) :
    up X X (L := L) fr ^ 2 - b • up X X (L := L) fr + c • 1 = 0 :=
  ReductionTower.castHom₂_quadratic (redEq X).symm
    (TauCeti.VeluPointMap.map_quadratic_relation hf (algebraMap 𝓀[K] 𝓀[L]))

end Up

end VasiuICM.TauCetiBridge.CommonField
