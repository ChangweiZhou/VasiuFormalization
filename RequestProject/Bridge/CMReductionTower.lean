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

/-! ### Transport of morphisms along equalities of curves -/

section Cast

variable {k : Type*} [Field k] [DecidableEq k]

/-- Transport a morphism along equalities of its source and target curves. -/
def castHom₂ {A A' B B' : WeierstrassCurve k} (h₁ : A = A') (h₂ : B = B')
    (f : Hom A.toAffine B.toAffine) : Hom A'.toAffine B'.toAffine := by
  subst h₁; subst h₂; exact f

theorem castHom₂_pointMap {A A' B B' : WeierstrassCurve k} [A.IsElliptic] [B.IsElliptic]
    [A'.IsElliptic] [B'.IsElliptic] (h₁ : A = A') (h₂ : B = B')
    (f : Hom A.toAffine B.toAffine) (P : A.toAffine.Point) :
    (castHom₂ h₁ h₂ f).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h₁ P) =
      AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h₂ (f.pointMap P) := by
  subst h₁; subst h₂; rfl

theorem castHom₂_quadratic {A A' : WeierstrassCurve k} [A.IsElliptic] [A'.IsElliptic]
    (h : A = A') {f : Hom A.toAffine A.toAffine} {b c : ℤ} (hf : f ^ 2 - b • f + c • 1 = 0) :
    castHom₂ h h f ^ 2 - b • castHom₂ h h f + c • 1 = 0 := by
  subst h; exact hf

theorem cast_symm_cast {A A' : WeierstrassCurve k} (h : A = A') (P : A.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h.symm
      (AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h P) = P := by
  subst h; rfl

end Cast

section Step

variable (X Y : WeierstrassCurve K) [X.IsElliptic] [Y.IsElliptic] [IsMinimal 𝒪[K] X]
    [(integralModel 𝒪[K] X).IsElliptic] [IsMinimal 𝒪[K] Y] [(integralModel 𝒪[K] Y).IsElliptic]
    [(X.reduction 𝒪[K]).IsElliptic] [(Y.reduction 𝒪[K]).IsElliptic]
    [IsMinimal 𝒪[L] (X⁄L)] [(integralModel 𝒪[L] (X⁄L)).IsElliptic]
    [IsMinimal 𝒪[L] (Y⁄L)] [(integralModel 𝒪[L] (Y⁄L)).IsElliptic]
    [((X⁄L).reduction 𝒪[L]).IsElliptic] [((Y⁄L).reduction 𝒪[L]).IsElliptic]
    (hX : (X⁄L).reduction 𝒪[L] = (X.reduction 𝒪[K])⁄𝓀[L])
    (hY : (Y⁄L).reduction 𝒪[L] = (Y.reduction 𝒪[K])⁄𝓀[L])

/-- The base change of a reduced morphism, as a morphism of the reductions of the base
changes. -/
noncomputable def mapRed (fr : Hom (X.reduction 𝒪[K]).toAffine (Y.reduction 𝒪[K]).toAffine) :
    Hom ((X⁄L).reduction 𝒪[L]).toAffine ((Y⁄L).reduction 𝒪[L]).toAffine :=
  castHom₂ hX.symm hY.symm (fr.map (algebraMap 𝓀[K] 𝓀[L]))

/-- **One step of the tower**: point compatibility at a `K`-point transports to `L`, in plain
form. -/
theorem compat_step (f : Hom X.toAffine Y.toAffine)
    (fr : Hom (X.reduction 𝒪[K]).toAffine (Y.reduction 𝒪[K]).toAffine)
    (Q : X.toAffine.Point)
    (hQ : WeierstrassCurve.Affine.Point.reductionHom (valuation K) (f.pointMap Q) =
      fr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q)) :
    WeierstrassCurve.Affine.Point.reductionHom (W := (Y⁄L).toAffine) (valuation L)
        ((f.map (algebraMap K L)).pointMap (Q.mapAlong (algebraMap K L)
          (algebraMap K L).injective)) =
      (mapRed X Y hX hY fr).pointMap
        (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
          ((Q.mapAlong (algebraMap K L) (algebraMap K L).injective : (X⁄L).toAffine.Point))) := by
  have h1 := VeluPointMap.reductionHom_mapAlong_eq X hX Q
  have h2 := VeluPointMap.reductionHom_mapAlong_eq Y hY (f.pointMap Q)
  have hmid : AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hY
      (WeierstrassCurve.Affine.Point.reductionHom (W := (Y⁄L).toAffine) (valuation L)
        ((f.map (algebraMap K L)).pointMap (Q.mapAlong (algebraMap K L)
          (algebraMap K L).injective))) =
      (fr.map (algebraMap 𝓀[K] 𝓀[L])).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hX
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
            (Q.mapAlong (algebraMap K L) (algebraMap K L).injective))) := by
    rw [Hom.pointMap_map]
    refine h2.trans ?_
    rw [h1, hQ]
    exact (Hom.pointMap_map fr (algebraMap 𝓀[K] 𝓀[L]) _).symm
  refine (cast_symm_cast hY _).symm.trans ?_
  rw [hmid, mapRed]
  refine Eq.trans ?_ (congrArg (castHom₂ hX.symm hY.symm (fr.map (algebraMap 𝓀[K] 𝓀[L]))).pointMap
    (cast_symm_cast hX _))
  exact (castHom₂_pointMap hX.symm hY.symm _ _).symm

/-- **One step of the tower for an arbitrary pair of points**: if `red R = fr (red Q)` at level
`K`, then the same holds for the images at level `L`. -/
theorem compat_point (fr : Hom (X.reduction 𝒪[K]).toAffine (Y.reduction 𝒪[K]).toAffine)
    (Q : X.toAffine.Point) (R : Y.toAffine.Point)
    (hQ : WeierstrassCurve.Affine.Point.reductionHom (valuation K) R =
      fr.pointMap (WeierstrassCurve.Affine.Point.reductionHom (valuation K) Q)) :
    WeierstrassCurve.Affine.Point.reductionHom (W := (Y⁄L).toAffine) (valuation L)
        (R.mapAlong (algebraMap K L) (algebraMap K L).injective) =
      (mapRed X Y hX hY fr).pointMap
        (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
          ((Q.mapAlong (algebraMap K L) (algebraMap K L).injective : (X⁄L).toAffine.Point))) := by
  have h1 := VeluPointMap.reductionHom_mapAlong_eq X hX Q
  have h2 := VeluPointMap.reductionHom_mapAlong_eq Y hY R
  have hmid : AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hY
      (WeierstrassCurve.Affine.Point.reductionHom (W := (Y⁄L).toAffine) (valuation L)
        (R.mapAlong (algebraMap K L) (algebraMap K L).injective)) =
      (fr.map (algebraMap 𝓀[K] 𝓀[L])).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hX
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
            (Q.mapAlong (algebraMap K L) (algebraMap K L).injective))) := by
    refine h2.trans ?_
    rw [h1, hQ]
    exact (Hom.pointMap_map fr (algebraMap 𝓀[K] 𝓀[L]) _).symm
  refine (cast_symm_cast hY _).symm.trans ?_
  rw [hmid, mapRed]
  refine Eq.trans ?_ (congrArg (castHom₂ hX.symm hY.symm (fr.map (algebraMap 𝓀[K] 𝓀[L]))).pointMap
    (cast_symm_cast hX _))
  exact (castHom₂_pointMap hX.symm hY.symm _ _).symm

end Step

end VasiuICM.TauCetiBridge.ReductionTower
