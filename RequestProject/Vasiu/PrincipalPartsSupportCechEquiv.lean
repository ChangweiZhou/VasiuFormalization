import RequestProject.Vasiu.IdentityDistinguishedSupportCover
import RequestProject.Vasiu.IdentityPrincipalPartsWholePreimage
import RequestProject.Vasiu.ActualCechH0Kernel

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  (n : ℕ) {κ : Type u} (W : Option κ → A.carrier.Opens)
  (hoff : ∀ (i : κ) (Z : A.carrier.Opens), Z ≤ W (some i) →
    ∀ z : Γ(A.identityPrincipalPartsModule n,Z), z = 0)

include hoff in
/-- All mixed support-chart coordinates vanish; the sole diagonal cancels. -/
theorem identityPrincipalParts_support_differential_eq_zero :
    differential A.hom (A.identityPrincipalPartsModule n) W = 0 := by
  ext z ij
  rcases ij with ⟨i,j⟩
  cases i with
  | none =>
    cases j with
    | none =>
      change restrict A.hom (A.identityPrincipalPartsModule n)
        (show W none ⊓ W none ≤ W none from inf_le_left) (z none) -
        restrict A.hom (A.identityPrincipalPartsModule n)
        (show W none ⊓ W none ≤ W none from inf_le_right) (z none) = 0
      exact sub_self _
    | some j => exact hoff j _ inf_le_right _
  | some i => exact hoff i _ inf_le_left _

/-- The actual native gluing equalizer is all of C0 on this cover. -/
def identityPrincipalPartsSupportC0Equiv (hcover : iSup W = ⊤) :
    baseSections A.hom (A.identityPrincipalPartsModule n) ⊤ ≃ₗ[Γ(S,⊤)]
      C0 A.hom (A.identityPrincipalPartsModule n) W :=
  LinearEquiv.ofBijective (restrictGlobal A.hom (A.identityPrincipalPartsModule n) W) (by
    constructor
    · intro z z' h
      apply (globalToKernel_bijective A.hom (A.identityPrincipalPartsModule n) W hcover).1
      exact Subtype.ext h
    · intro c
      have hc : differential A.hom (A.identityPrincipalPartsModule n) W c = 0 := by
        rw [A.identityPrincipalParts_support_differential_eq_zero n W hoff]
        rfl
      obtain ⟨z,hz⟩ :=
        (globalToKernel_bijective A.hom (A.identityPrincipalPartsModule n) W hcover).2 ⟨c,hc⟩
      exact ⟨z,congrArg Subtype.val hz⟩)

/-- Global sections restricted to every actual pair intersection. -/
def identityPrincipalPartsSupportToC1 :
    baseSections A.hom (A.identityPrincipalPartsModule n) ⊤ →ₗ[Γ(S,⊤)]
      C1 A.hom (A.identityPrincipalPartsModule n) W :=
  LinearMap.pi fun _ => restrict A.hom (A.identityPrincipalPartsModule n) le_top

include hoff in
/-- The only nonzero PP C1 coordinate is (none,none), whose identity
neighborhood restriction is bijective by the checked original support lemma. -/
theorem identityPrincipalPartsSupportToC1_bijective
    (hpre : A.one ⁻¹ᵁ W none = ⊤) :
    Function.Bijective (A.identityPrincipalPartsSupportToC1 n W) := by
  have hdiag : A.one ⁻¹ᵁ (W none ⊓ W none) = ⊤ := by simpa only [inf_idem] using! hpre
  have hr : Function.Bijective
      (restrict A.hom (A.identityPrincipalPartsModule n)
        (show W none ⊓ W none ≤ ⊤ from le_top)) :=
    A.identityPrincipalParts_restriction_bijective ⊤ (W none ⊓ W none) (by simp) hdiag n
  constructor
  · intro z z' h
    apply hr.1
    exact congrFun h (none,none)
  · intro c
    obtain ⟨z,hz⟩ := hr.2 (c (none,none))
    refine ⟨z,?_⟩
    funext ij
    rcases ij with ⟨i,j⟩
    cases i with
    | none =>
      cases j with
      | none => exact hz
      | some j => exact (hoff j _ inf_le_right _).trans (hoff j _ inf_le_right _).symm
    | some i => exact (hoff i _ inf_le_left _).trans (hoff i _ inf_le_left _).symm

/-- Actual R-linear C1 identification; no PP pushforward base change assumed. -/
def identityPrincipalPartsSupportC1Equiv
    (hpre : A.one ⁻¹ᵁ W none = ⊤) :
    baseSections A.hom (A.identityPrincipalPartsModule n) ⊤ ≃ₗ[Γ(S,⊤)]
      C1 A.hom (A.identityPrincipalPartsModule n) W :=
  LinearEquiv.ofBijective (A.identityPrincipalPartsSupportToC1 n W)
    (A.identityPrincipalPartsSupportToC1_bijective n W hoff hpre)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsSupportC0Equiv
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsSupportC1Equiv
