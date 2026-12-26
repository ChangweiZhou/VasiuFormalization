import RequestProject.Foundations.IntegralBirationalScheme
import Mathlib.AlgebraicGeometry.Normalization

/-!
# A model with the same generic fibre, integral over a normalization, is the normalization

[Va3, proof of 3.4.1]: "`g₁` and `g₂` are integral morphisms between flat schemes over `O_(v)`
having the same generic fibre. The normality of `𝓟₁` and `𝓟₂` implies that `g₁` and `g₂` are
isomorphisms." Here `𝓟` is the relative normalization of a scheme `Y` in `f : X → Y` (Mathlib's
`Scheme.Hom.normalization`), `π ∈ Γ(Y, ⊤)` becomes a unit on `X` (so `X` lies over the generic
fibre), and `q : Q → 𝓟` is integral, without `π`-torsion and an isomorphism over `D(π)`.
Then `q` is an isomorphism. Nothing is assumed beyond the stated hypotheses.
-/

namespace VasiuICM.IntegralBirational

open AlgebraicGeometry CategoryTheory Opposite

universe u

theorem resTo_app {X Y : Scheme.{u}} (g : X ⟶ Y) (π : Γ(Y, ⊤)) (V : Y.Opens) :
    resTo (g.appTop π) (g ⁻¹ᵁ V) = g.app V (resTo π V) := by
  have := congr($(g.naturality (homOfLE le_top : V ⟶ ⊤).op).hom π)
  exact this.symm

theorem isIso_of_isIntegralHom_normalization {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] (π : Γ(Y, ⊤))
    (hunit : ∀ U : Y.Opens, IsAffineOpen U → IsUnit (f.app U (resTo π U)))
    {Q : Scheme.{u}} (q : Q ⟶ f.normalization) [IsIntegralHom q]
    (hgen : ∀ W : f.normalization.Opens, IsAffineOpen W →
      W ≤ f.normalization.basicOpen (f.fromNormalization.appTop π) → IsIso (q.app W))
    (htorsQ : ∀ U : Y.Opens, IsAffineOpen U → ∀ (n : ℕ) (r : Γ(Q, q ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U)),
      q.app _ (resTo (f.fromNormalization.appTop π) (f.fromNormalization ⁻¹ᵁ U)) ^ n * r = 0 →
        r = 0) :
    IsIso q := by
  set ν := f.fromNormalization
  refine isIso_of_isIntegralHom_of_cover q (ν.appTop π) (fun V : Y.affineOpens => ν ⁻¹ᵁ V)
    (fun V => V.2.preimage ν) ?_ hgen ?_ (fun V => htorsQ V V.2) ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]; rfl
  · rintro ⟨V, hV⟩ n r hr
    letI := (f.app V).hom.toAlgebra
    set e := f.normalizationObjIso hV
    have he : e.hom (resTo (ν.appTop π) (ν ⁻¹ᵁ V)) =
        algebraMap Γ(Y, V) (integralClosure Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) (resTo π V) := by
      rw [resTo_app, f.fromNormalization_app hV]
      change (e.inv ≫ e.hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    have h := congrArg e.hom.hom hr
    rw [map_mul, map_pow, he, map_zero] at h
    have := (integralClosure_piNormal (C := Γ(X, f ⁻¹ᵁ V)) (resTo π V) (hunit V hV)).1 n _ h
    have hinj : Function.Injective e.hom.hom := (ConcreteCategory.isIso_iff_bijective e.hom).mp
      inferInstance |>.1
    exact hinj (this.trans (map_zero _).symm)
  · rintro ⟨V, hV⟩
    letI := (f.app V).hom.toAlgebra
    set e := f.normalizationObjIso hV
    have he : e.hom (resTo (ν.appTop π) (ν ⁻¹ᵁ V)) =
        algebraMap Γ(Y, V) (integralClosure Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) (resTo π V) := by
      rw [resTo_app, f.fromNormalization_app hV]
      change (e.inv ≫ e.hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    haveI := (hV.preimage ν).isLocalization_basicOpen (resTo (ν.appTop π) (ν ⁻¹ᵁ V))
    refine closed_of_ringEquiv (A := Γ(f.normalization, ν ⁻¹ᵁ V)) e.commRingCatIsoToRingEquiv
      (resTo (ν.appTop π) (ν ⁻¹ᵁ V)) ?_ _
    have hes : e.commRingCatIsoToRingEquiv (resTo (ν.appTop π) (ν ⁻¹ᵁ V)) =
        algebraMap Γ(Y, V) (integralClosure Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) (resTo π V) := he
    generalize e.commRingCatIsoToRingEquiv (resTo (ν.appTop π) (ν ⁻¹ᵁ V)) = t at hes ⊢
    subst hes
    exact (integralClosure_piNormal (C := Γ(X, f ⁻¹ᵁ V)) (resTo π V) (hunit V hV)).2

end VasiuICM.IntegralBirational
