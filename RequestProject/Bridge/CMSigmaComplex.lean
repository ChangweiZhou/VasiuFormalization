import RequestProject.Bridge.CMTorsionPoints
import RequestProject.Bridge.CMAnalyticSigma

/-!
# A field automorphism of `ℂ` on the points of lattice curves

For a ring automorphism `σ` of `ℂ` with `σ E_Λ = E_Λ'`, transport of points along `σ` is an
additive map `s_σ : ℂ/Λ → ℂ/Λ'`. If `[m] (σ P) = a P + e [θ] P` at the point `P` of `z` then
`m s_σ(z) ≡ (a + e θ) z mod Λ`, the hypothesis of `AnalyticSigma.sigma_eq_of_mu_level`.
-/

set_option backward.isDefEq.respectTransparency true

open WeierstrassCurve TauCeti TauCeti.Isogeny

namespace VasiuICM.TauCetiBridge.SigmaComplex

open AnalyticCM

variable {L L' : PeriodPair} (σ : ℂ ≃+* ℂ)
  (hcurve : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'.weierstrassCurve)

/-- Transport of complex points along `σ`, on the analytic side. -/
noncomputable def sC : ℂ ⧸ L.lattice.toAddSubgroup →+ ℂ ⧸ L'.lattice.toAddSubgroup :=
  L'.weierstrassPointEquiv.symm.toAddMonoidHom.comp
    ((AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hcurve).toAddMonoidHom.comp
      ((Affine.Point.mapAlongHom (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective).comp
        L.weierstrassPointEquiv.toAddMonoidHom))

theorem weierstrassPoint_sC (z : ℂ) :
    L'.weierstrassPointEquiv (sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup)) =
      AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hcurve
        ((L.weierstrassPoint z).mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective) := by
  simp [sC, Affine.Point.mapAlongHom_apply]

/-- **From `[m] (σ P) = a P + e [θ] P` to `m s_σ(z) ≡ (a + e θ) z`.** -/
theorem mulMap_sC_eq {m θ : ℂˣ} (hm : ∀ z ∈ L'.lattice, (m : ℂ) * z ∈ L.lattice)
    (hθ : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice) (a e : ℤ) (z : ℂ)
    (H : (Hom.ofIsogeny (scalarIsogeny m hm)).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hcurve
          ((L.weierstrassPoint z).mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective)) =
      a • L.weierstrassPoint z + e • (Hom.ofIsogeny (scalarIsogeny θ hθ)).pointMap
        (L.weierstrassPoint z)) :
    AnalyticSigma.mulMap L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
        (fun x hx ↦ hm x hx) (sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup)) =
      (((a + e * (θ : ℂ)) * z : ℂ) : ℂ ⧸ L.lattice.toAddSubgroup) := by
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (sC σ hcurve (z : ℂ ⧸ L.lattice.toAddSubgroup))
  have h1 : L'.weierstrassPoint w = AddEquiv.cast
      (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hcurve
        ((L.weierstrassPoint z).mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective) := by
    rw [← weierstrassPoint_sC σ hcurve z, ← hw, PeriodPair.weierstrassPointEquiv_mk]
  rw [← h1, pointMap_scalarIsogeny_weierstrassPoint, pointMap_scalarIsogeny_weierstrassPoint] at H
  simp only [← PeriodPair.weierstrassPointHom_apply] at H
  rw [← map_zsmul, ← map_zsmul, ← map_add, PeriodPair.weierstrassPointHom_apply,
    PeriodPair.weierstrassPointHom_apply, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff] at H
  rw [← hw]
  change ((((m : ℂ) * w : ℂ)) : ℂ ⧸ L.lattice.toAddSubgroup) = _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have : (m : ℂ) * w - (a + e * (θ : ℂ)) * z = (m : ℂ) * w - (a • z + e • ((θ : ℂ) * z)) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact H

theorem sC_injective : Function.Injective (sC σ hcurve) := by
  intro x y hxy
  simp only [sC, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    EmbeddingLike.apply_eq_iff_eq] at hxy
  rw [Affine.Point.mapAlongHom_apply, Affine.Point.mapAlongHom_apply] at hxy
  exact L.weierstrassPointEquiv.injective (Affine.Point.mapAlong_injective _ _ hxy)

end VasiuICM.TauCetiBridge.SigmaComplex
