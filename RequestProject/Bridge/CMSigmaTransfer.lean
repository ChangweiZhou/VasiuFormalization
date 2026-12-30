import RequestProject.Bridge.CMSigmaComplex
import RequestProject.Bridge.CMSigmaGlobal

/-!
# From the identity over a number field to the analytic identity

Let `F ⊆ ℂ` contain the invariants of `Λ, Λ'`, `σ` a ring automorphism of `ℂ` with `σ(F) = F`
and `σ E_Λ = E_Λ'`, and `μ, φ` the descents to `F` of `z ↦ m z` and `z ↦ θ z`. If
`μ (σ Q) = a Q + e φ Q` at an `F`-point `Q` over the complex point of `z`, then
`[m] (σ P_z) = a P_z + e [θ] P_z` over `ℂ`, the hypothesis of `SigmaComplex.mulMap_sC_eq`.
-/

set_option backward.isDefEq.respectTransparency true

open WeierstrassCurve TauCeti TauCeti.Isogeny

namespace VasiuICM.TauCetiBridge.SigmaTransfer

open AnalyticCM

theorem cast_mapAlong_comm {k k' : Type*} [Field k] [Field k'] [DecidableEq k] [DecidableEq k']
    (f : k →+* k') {A B : WeierstrassCurve k} (h : A = B) (R : A.toAffine.Point) :
    (AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h R).mapAlong f
        f.injective =
      AddEquiv.cast (M := fun E : WeierstrassCurve k' ↦ E.toAffine.Point)
        (congrArg (fun E ↦ E.map f) h) (R.mapAlong f f.injective) := by
  subst h; rfl

theorem cast_cast {k : Type*} [Field k] [DecidableEq k] {A B C : WeierstrassCurve k} (h₁ : A = B)
    (h₂ : B = C) (h₃ : A = C) (x : A.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h₂
        (AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h₁ x) =
      AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h₃ x := by
  subst h₁; subst h₂; rfl

variable {L L' : PeriodPair} (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F)
  (h2' : L'.g₂ ∈ F) (h3' : L'.g₃ ∈ F) (σ : ℂ ≃+* ℂ) (σF : F ≃+* F)
  (hσ : ∀ x : F, ((σF x : F) : ℂ) = σ x)
  (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve)
  (hWσ : (latticeCurveOver L F h2 h3).map (σF : F →+* F) = latticeCurveOver L' F h2' h3')

include hσ in
theorem transport_point (Q : (latticeCurveOver L F h2 h3).toAffine.Point) :
    (AddEquiv.cast (M := fun E : WeierstrassCurve F ↦ E.toAffine.Point) hWσ
        (Q.mapAlong (σF : F →+* F) (σF : F →+* F).injective)).mapAlong (algebraMap F ℂ)
        (algebraMap F ℂ).injective =
      AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hcurve
        ((Q.mapAlong (algebraMap F ℂ) (algebraMap F ℂ).injective).mapAlong (σ : ℂ →+* ℂ)
          (σ : ℂ →+* ℂ).injective) := by
  have hring : (σ : ℂ →+* ℂ).comp (algebraMap F ℂ) = (algebraMap F ℂ).comp (σF : F →+* F) :=
    RingHom.ext fun x ↦ (hσ x).symm
  refine (cast_mapAlong_comm (algebraMap F ℂ) hWσ _).trans ?_
  have e1 : (Q.mapAlong (σF : F →+* F) (σF : F →+* F).injective).mapAlong (algebraMap F ℂ)
      (algebraMap F ℂ).injective =
      AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
        (congrArg (fun f ↦ (latticeCurveOver L F h2 h3).map f) hring)
        ((Q.mapAlong (algebraMap F ℂ) (algebraMap F ℂ).injective).mapAlong (σ : ℂ →+* ℂ)
          (σ : ℂ →+* ℂ).injective) := by
    rw [Affine.Point.mapAlong_mapAlong, Affine.Point.mapAlong_mapAlong]
    exact (SigmaGlobal.cast_mapAlong' (latticeCurveOver L F h2 h3) hring Q).symm
  rw [e1]
  exact cast_cast _ _ _ _

include hσ in
/-- **The identity over `F` gives the identity over `ℂ`.** -/
theorem complex_identity {m θ : ℂˣ} (hm : ∀ z ∈ L'.lattice, (m : ℂ) * z ∈ L.lattice)
    (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice)
    (μd : Isogeny (latticeCurveOver L' F h2' h3').toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hμd : μd.map (algebraMap F ℂ) = scalarIsogeny m hm)
    (φd : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine)
    (hφd : φd.map (algebraMap F ℂ) = scalarIsogeny θ hθ) (a e : ℤ) (z : ℂ)
    (Q : (latticeCurveOver L F h2 h3).toAffine.Point)
    (hQz : Q.mapAlong (algebraMap F ℂ) (algebraMap F ℂ).injective = L.weierstrassPoint z)
    (hQ : (Hom.ofIsogeny μd).pointMap (AddEquiv.cast
        (M := fun E : WeierstrassCurve F ↦ E.toAffine.Point) hWσ
        (Q.mapAlong (σF : F →+* F) (σF : F →+* F).injective)) =
      a • Q + e • (Hom.ofIsogeny φd).pointMap Q) :
    (Hom.ofIsogeny (scalarIsogeny m hm)).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hcurve
          ((L.weierstrassPoint z).mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective)) =
      a • L.weierstrassPoint z + e • (Hom.ofIsogeny (scalarIsogeny θ hθ)).pointMap
        (L.weierstrassPoint z) := by
  have h := congrArg (fun P ↦ P.mapAlong (algebraMap F ℂ) (algebraMap F ℂ).injective) hQ
  rw [← Hom.pointMap_map, Hom.ofIsogeny_map, hμd,
    transport_point F h2 h3 h2' h3' σ σF hσ hcurve hWσ, hQz] at h
  refine h.trans ?_
  rw [← Affine.Point.mapAlongHom_apply, map_add, map_zsmul, map_zsmul,
    Affine.Point.mapAlongHom_apply, Affine.Point.mapAlongHom_apply, ← Hom.pointMap_map,
    Hom.ofIsogeny_map, hφd, hQz]
  rfl

end VasiuICM.TauCetiBridge.SigmaTransfer
