import RequestProject.Bridge.CMCommonField
import RequestProject.Bridge.CMReducedActionLocal

/-!
# Morphisms killing the invariant differential

A morphism `f : A → B` kills `ω` when `f^* ω_B = 0`. The relative Frobenius does, the property
passes to base changes, transports and composites `g ∘ f`, and an endomorphism killing `ω` has
differential coefficient `0`. Also: degrees and differential coefficients of transported reduced
morphisms.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge.KillsOmega

section General

variable {F : Type*} [Field F]

/-- `f^* ω_B = 0`. -/
def Kills {A B : WeierstrassCurve.Affine F} [A.IsElliptic] [B.IsElliptic] (f : Hom A B) : Prop :=
  f.pullbackDifferential (invariantDifferential B) = 0

theorem kills_map {K : Type*} [Field K] {A B : WeierstrassCurve.Affine F} [A.IsElliptic]
    [B.IsElliptic] (f : Hom A B) (φ : F →+* K) (h : Kills f) : Kills (f.map φ) := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨ψ, rfl⟩
  · rw [Kills, Hom.zero_map, Hom.pullbackDifferential_zero]; rfl
  · rw [Kills, Hom.ofIsogeny_map, Hom.pullbackDifferential_ofIsogeny]
    rw [Kills, Hom.pullbackDifferential_ofIsogeny] at h
    have := Isogeny.map_pullbackDifferential_invariantDifferential_eq_smul ψ φ (c := 0)
      (by rw [h, zero_smul])
    rw [this, map_zero, zero_smul]

theorem kills_comp {A B C : WeierstrassCurve.Affine F} [A.IsElliptic] [B.IsElliptic]
    [C.IsElliptic] (g : Hom B C) (f : Hom A B) (h : Kills f) : Kills (g.comp f) := by
  rw [Kills, Hom.pullbackDifferential_comp, LinearMap.comp_apply]
  obtain ⟨c, hc⟩ : ∃ c : F, g.pullbackDifferential (invariantDifferential C) =
      c • invariantDifferential B := by
    rcases Hom.eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
    · exact ⟨0, by rw [Hom.pullbackDifferential_zero, zero_smul]; rfl⟩
    · rw [Hom.pullbackDifferential_ofIsogeny]
      exact (Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul ψ).exists
  rw [hc, map_smul, h, smul_zero]

theorem diffCoeff_eq_zero_of_kills {A : WeierstrassCurve.Affine F} [A.IsElliptic] {f : Hom A A}
    (h : Kills f) : diffCoeff f = 0 :=
  diffCoeff_eq_of_pullbackDifferential (by rw [h, zero_smul])

end General

section Cast

variable {k : Type*} [Field k] [DecidableEq k]

theorem kills_castHom₂ {A A' B B' : WeierstrassCurve k} [A.IsElliptic] [A'.IsElliptic]
    [B.IsElliptic] [B'.IsElliptic] (h₁ : A = A') (h₂ : B = B') (f : Hom A.toAffine B.toAffine)
    (h : Kills f) : Kills (ReductionTower.castHom₂ h₁ h₂ f) := by
  subst h₁; subst h₂; exact h

theorem degree_castHom₂ {A A' B B' : WeierstrassCurve k} (h₁ : A = A') (h₂ : B = B')
    (f : Hom A.toAffine B.toAffine) : (ReductionTower.castHom₂ h₁ h₂ f).degree = f.degree := by
  subst h₁; subst h₂; rfl

theorem diffCoeff_castHom₂ {A A' : WeierstrassCurve k} [A.IsElliptic] [A'.IsElliptic]
    (h : A = A') (f : Hom A.toAffine A.toAffine) :
    diffCoeff (ReductionTower.castHom₂ h h f) = diffCoeff f := by
  subst h; rfl

theorem kills_relativeFrobenius {p : ℕ} [Fact p.Prime] [ExpChar k p] (W : WeierstrassCurve.Affine k)
    [W.IsElliptic] : Kills (Hom.ofIsogeny (relativeFrobeniusIsogeny p W)) := by
  rw [Kills, Hom.pullbackDifferential_ofIsogeny]
  by_contra h
  haveI := (isSeparable_iff_pullbackDifferential_ne_zero (relativeFrobeniusIsogeny p W)).2 h
  have h1 := inseparableDegree_eq_one_of_isSeparable (relativeFrobeniusIsogeny p W)
  rw [inseparableDegree_relativeFrobeniusIsogeny] at h1
  exact (Fact.out : p.Prime).one_lt.ne' h1

end Cast

section Up

open CommonField

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
  [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]
  (X Y : WeierstrassCurve K) [X.IsElliptic] [Y.IsElliptic] [IsMinimal 𝒪[K] X]
  [(integralModel 𝒪[K] X).IsElliptic] [IsMinimal 𝒪[K] Y] [(integralModel 𝒪[K] Y).IsElliptic]

theorem kills_up (fr : Hom (X.reduction 𝒪[K]).toAffine (Y.reduction 𝒪[K]).toAffine)
    (h : Kills fr) : Kills (up (L := L) X Y fr) := by
  haveI := reduction_isElliptic X; haveI := reduction_isElliptic Y
  haveI := reduction_isElliptic (X⁄L); haveI := reduction_isElliptic (Y⁄L)
  exact kills_castHom₂ _ _ _ (kills_map _ _ h)

theorem degree_up (fr : Hom (X.reduction 𝒪[K]).toAffine (Y.reduction 𝒪[K]).toAffine) :
    (up (L := L) X Y fr).degree = fr.degree :=
  (degree_castHom₂ _ _ _).trans (Hom.degree_map _ _)

theorem diffCoeff_up (fr : Hom (X.reduction 𝒪[K]).toAffine (X.reduction 𝒪[K]).toAffine) :
    diffCoeff (up (L := L) X X fr) = algebraMap 𝓀[K] 𝓀[L] (diffCoeff fr) := by
  haveI := reduction_isElliptic X
  haveI := reduction_isElliptic (X := X⁄L)
  exact (diffCoeff_castHom₂ _ _).trans (VasiuICM.CMReducedLocal.diffCoeff_map _ _)

end Up

section Frob

open CommonField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
  (σ : K ≃+* K) (hσ : ∀ x, valuation K (σ x) = valuation K x)
  (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
  [(W.map (σ : K →+* K)).IsElliptic] [IsMinimal 𝒪[K] (W.map (σ : K →+* K))]
  [(integralModel 𝒪[K] (W.map (σ : K →+* K))).IsElliptic]
  (p : ℕ) [ExpChar 𝓀[K] p]
  (hfrob : ∀ x, ReductionAut.σbar (valuation K) σ hσ x = x ^ p)

theorem kills_frobRed [Fact p.Prime] : Kills (frobRed σ hσ W p hfrob) := by
  haveI := reduction_isElliptic W; haveI := reduction_isElliptic (W.map (σ : K →+* K))
  exact kills_castHom₂ _ _ _ (kills_relativeFrobenius _)

theorem degree_frobRed : (frobRed σ hσ W p hfrob).degree = p :=
  (degree_castHom₂ _ _ _).trans ((Hom.degree_ofIsogeny _).trans
    (degree_relativeFrobeniusIsogeny _ _))

end Frob

end VasiuICM.TauCetiBridge.KillsOmega
