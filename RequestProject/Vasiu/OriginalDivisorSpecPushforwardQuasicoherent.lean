import RequestProject.Vasiu.OriginalDivisorBasicOpenLocalization
import RequestProject.Vasiu.DonorAffineQuasicoherent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact Spec coefficient conversion, followed
by the approved affine localization-to-quasicoherence converse. No proper
finiteness, finite generation, local freeness, or arbitrary basechange assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Native R scalar multiplication on a pushforward agrees with the original
structural Γ(Spec R,top) scalar action through the literal ΓSpecIso inverse. -/
theorem pushforwardSpec_smul {R : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec R) (M : X.Modules) (W : (Spec R).Opens) (a : R)
    (x : Γ((Scheme.Modules.pushforward p).obj M,W)) :
    a • x = @SMul.smul Γ(X,p ⁻¹ᵁ W) Γ(M,p ⁻¹ᵁ W) inferInstance
      ((p.appLE ⊤ (p ⁻¹ᵁ W) (by simp)).hom ((Scheme.ΓSpecIso R).inv a)) x := by
  rw [Scheme.Modules.smul_Spec_def]
  change @SMul.smul Γ(X,p ⁻¹ᵁ W) Γ(M,p ⁻¹ᵁ W) inferInstance
    (p.app W (((Spec R).presheaf.map W.leTop.op) ((Scheme.ΓSpecIso R).inv a))) x =
    @SMul.smul Γ(X,p ⁻¹ᵁ W) Γ(M,p ⁻¹ᵁ W) inferInstance
      ((p.appLE ⊤ (p ⁻¹ᵁ W) (by simp)).hom ((Scheme.ΓSpecIso R).inv a)) x
  congr 1
  have he : p.appLE W (p ⁻¹ᵁ W) le_rfl = p.app W := p.appLE_eq_app
  have h := ConcreteCategory.congr_hom
    (p.map_appLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ W from le_rfl) W.leTop.op)
    ((Scheme.ΓSpecIso R).inv a)
  rw [he] at h
  exact h

/-- Actual structural-ring localization yields the native R-linear
localization predicate for the native pushforward. -/
theorem pushforwardSpec_isLocalizing_of_sections_localize
    {R : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec R) (M : X.Modules)
    (hloc : ∀ r : Γ(Spec R,⊤), IsLocalizedModule (.powers r)
      (ActualCech.restrict p M
        (show p ⁻¹ᵁ (Spec R).basicOpen r ≤ ⊤ from le_top))) :
    IsLocalizing (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward p).obj M)) := by
  let P := (Scheme.Modules.pushforward p).obj M
  intro r
  let W := PrimeSpectrum.basicOpen r
  let ρ := (Scheme.ΓSpecIso R).inv
  let ψ := ActualCech.restrict p M (show p ⁻¹ᵁ W ≤ ⊤ from le_top)
  have hψ : IsLocalizedModule (.powers (ρ r)) ψ := by
    have H : ∀ V : (Spec R).Opens,
        V = (Spec R).basicOpen (ρ r) → IsLocalizedModule (.powers (ρ r))
          (ActualCech.restrict p M (show p ⁻¹ᵁ V ≤ ⊤ from le_top)) := by
      intro V hV
      subst V
      exact hloc (ρ r)
    exact H W (basicOpen_eq_of_affine r).symm
  letI := hψ
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
  · exact P.isUnit_algebraMap_end_of_le_basicOpen r le_rfl
  · intro x
    obtain ⟨n,y,hy⟩ := IsLocalizedModule.Away.surj ψ (ρ r)
      (x : ActualCech.baseSections p M (p ⁻¹ᵁ W))
    refine ⟨n,y,?_⟩
    rw [pushforwardSpec_smul p M W]
    rw [map_pow]
    exact hy
  · intro x hx
    have hx' : ψ (x : ActualCech.baseSections p M ⊤) = 0 := hx
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers (ρ r)) ψ).mp hx'
    refine ⟨n,?_⟩
    rw [pushforwardSpec_smul p M ⊤]
    rw [map_pow]
    exact hn

namespace AbelianSchemeCore
variable {R : CommRingCat.{u}} (A : AbelianSchemeCore (Spec R))
    [SmoothOfRelativeDimension 1 A.hom]

/-- Actual identity-divisor pushforward is natively quasicoherent over Spec R,
for arbitrary R, from the produced finite affine framed cover and localization. -/
theorem identityDivisor_pushforward_isQuasicoherent_Spec (n : ℕ) :
    ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)).IsQuasicoherent := by
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
  apply (isIso_fromTildeΓ_iff_isLocalizing _).mpr
  exact pushforwardSpec_isLocalizing_of_sections_localize A.hom
    (A.identityDivisorModule n) (A.identityDivisor_sections_basicOpen_isLocalizedModule n)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.pushforwardSpec_smul
#print axioms VasiuICM.pushforwardSpec_isLocalizing_of_sections_localize
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_pushforward_isQuasicoherent_Spec
