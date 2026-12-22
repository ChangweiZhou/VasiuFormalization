import RequestProject.Vasiu.OriginalDivisorGlobalLeadingKernel
import RequestProject.Vasiu.ModulePushforwardChartRestriction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native base-linear leading coefficients. The source retains its native
pushforward Γ(S,V)-module action. Only chart sections are restricted along
the ACTUAL structure map, and the actual identity augmentation returns to R. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

def identityDivisorLeadingCoefficient
    (n : ℕ) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (ξ : Γ((A.one.ker ^ n).toModules,U.1)) :
    Γ((pushforward A.hom).obj (A.identityDivisorModule n),V.1) →ₗ[Γ(S,V.1)] Γ(S,V.1) := by
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : Module Γ(S,V.1) Γ(A.identityDivisorModule n,U.1) :=
    Module.compHom _ (algebraMap Γ(S,V.1) Γ(A.carrier,U.1))
  letI : IsScalarTower Γ(S,V.1) Γ(A.carrier,U.1)
      Γ(A.identityDivisorModule n,U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let ev : Γ(A.identityDivisorModule n,U.1) →ₗ[Γ(A.carrier,U.1)] Γ(A.carrier,U.1) :=
    { toFun := A.identityDivisorFrameCoefficient n U.1 ξ
      map_add' := fun a b => localHomEval_add a b ξ
      map_smul' := fun c a => localHomEval_smul c a ξ }
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  exact σ.toLinearMap.comp ((ev.restrictScalars Γ(S,V.1)).comp
    (IdentityChart.pushforwardChartRestriction A.hom (A.identityDivisorModule n) U V hUV))

@[simp] theorem identityDivisorLeadingCoefficient_apply
    (n : ℕ) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (ξ : Γ((A.one.ker ^ n).toModules,U.1))
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),V.1)) :
    A.identityDivisorLeadingCoefficient n U V hUV hpre ξ s =
      IdentityChart.augmentationRingHom A.one U V hpre
        (A.identityDivisorFrameCoefficient n U.1 ξ
          ((A.identityDivisorModule n).presheaf.map (homOfLE hUV).op s)) := rfl

/-- The actual native Γ(S,V)-linear kernel equals the image of the actual
native pushforward order map. No scalar module on source sections is changed. -/
theorem identityDivisorLeadingCoefficient_ker
    [SmoothOfRelativeDimension 1 A.hom]
    (n : ℕ) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξn : Γ((A.one.ker ^ n).toModules,U.1)) (hframe : IsFrameOn ξn U.1)
    (ξnext : Γ((A.one.ker ^ (n+1)).toModules,U.1))
    (hnextframe : IsFrameOn ξnext U.1)
    (hξn : Hom.app (A.one.ker ^ n).toModulesι U.1 ξn = t^n)
    (hξnext : Hom.app (A.one.ker ^ (n+1)).toModulesι U.1 ξnext = t^(n+1)) :
    LinearMap.ker (A.identityDivisorLeadingCoefficient (n+1) U V hUV hpre ξnext) =
      LinearMap.range
        ((((pushforward A.hom).map (A.identityDivisorOrderMap (Nat.le_succ n))).val.app
          (op V.1)).hom) := by
  ext s
  change A.identityDivisorLeadingCoefficient (n+1) U V hUV hpre ξnext s = 0 ↔
    ∃ a, Hom.app (A.identityDivisorOrderMap (Nat.le_succ n)) (A.hom ⁻¹ᵁ V.1) a = s
  rw [A.identityDivisorLeadingCoefficient_apply]
  exact A.identityDivisor_leading_coefficient_zero_iff_global_order_image
    n U V hUV hpre t hI ξn hframe ξnext hnextframe hξn hξnext s

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorLeadingCoefficient
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorLeadingCoefficient_ker
