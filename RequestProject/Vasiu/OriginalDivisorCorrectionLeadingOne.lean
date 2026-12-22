-- Local coefficient of the ACTUAL higher PP
-- correction is one. The global correction/lift is supplied by the separate
-- checked M145 consumer, not by a cohomology-surjectivity assumption.
import RequestProject.Vasiu.OriginalDivisorLeadingCoefficientKernel
import RequestProject.Vasiu.OriginalPrincipalPartsCorrectionLift
import RequestProject.Vasiu.OriginalLeadingCoefficientPrincipalParts

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

def identityDivisorFrameCoefficientLinear (n : ℕ) (U : A.carrier.Opens)
    (ξ : Γ((A.one.ker ^ n).toModules,U)) :
    Γ(A.identityDivisorModule n,U) →ₗ[Γ(A.carrier,U)] Γ(A.carrier,U) where
  toFun := A.identityDivisorFrameCoefficient n U ξ
  map_add' s z := localHomEval_add s z ξ
  map_smul' r s := localHomEval_smul r s ξ

theorem identityDivisor_order_eval_frame {m n : ℕ} (h : m ≤ n)
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ξm : Γ((A.one.ker ^ m).toModules,U.1)) (ξn : Γ((A.one.ker ^ n).toModules,U.1))
    (hm : Hom.app (A.one.ker ^ m).toModulesι U.1 ξm = t^m)
    (hn : Hom.app (A.one.ker ^ n).toModulesι U.1 ξn = t^n)
    (s : Γ(A.identityDivisorModule m,U.1)) :
    A.identityDivisorFrameCoefficient n U.1 ξn (Hom.app (A.identityDivisorOrderMap h) U.1 s) =
      t^(n-m) * A.identityDivisorFrameCoefficient m U.1 ξm s := by
  change (show Γ(A.carrier,U.1) from
    s.eval (Hom.app (A.identityIdealPowerOrderMap h) U.1 ξn)) =
      t^(n-m) * (show Γ(A.carrier,U.1) from s.eval ξm)
  rw [A.identityIdealPowerOrderMap_frame h U t ξm ξn hm hn]
  exact s.eval.map_smul (t^(n-m)) ξm

/-- For n≥1, an order-one correction has zero leading coefficient in order
n+1. Equality of PRINCIPAL PARTS suffices: the residual effective-unit section
also has zero augmentation. No chosen PP-basis compatibility is required. -/
theorem identityDivisor_corrected_principalPart_leading_one
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) (hnpos : 0 < n)
    (U : A.carrier.affineOpens) (V : S.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ1 : Γ((A.one.ker ^ (1 : ℕ)).toModules,U.1))
    (ξN : Γ((A.one.ker ^ (n+1)).toModules,U.1))
    (hξ1 : Hom.app (A.one.ker ^ (1 : ℕ)).toModulesι U.1 ξ1 = t)
    (hξN : Hom.app (A.one.ker ^ (n+1)).toModulesι U.1 ξN = t^(n+1))
    (η1 : Γ(A.identityDivisorModule 1,U.1))
    (ηN s : Γ(A.identityDivisorModule (n+1),U.1))
    (hηN : A.identityDivisorFrameCoefficient (n+1) U.1 ξN ηN = 1)
    (c : Γ(A.carrier,U.1))
    (hπ : Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1 s =
      Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1 ηN -
        c • Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1
          (Hom.app (A.identityDivisorPoleOrderMap n) U.1 η1)) :
    IdentityChart.augmentationRingHom A.one U V hpre
      (A.identityDivisorFrameCoefficient (n+1) U.1 ξN s) = 1 := by
  let ε := IdentityChart.augmentationRingHom A.one U V hpre
  let F := A.identityDivisorFrameCoefficientLinear (n+1) U.1 ξN
  let v := Hom.app (A.identityDivisorPoleOrderMap n) U.1 η1
  have hker : RingHom.ker ε = Ideal.span {t} := by
    rw [IdentityChart.augmentationRingHom_ker,hI]
  have ht : ε t = 0 := by
    apply RingHom.mem_ker.mp
    rw [hker]
    exact Ideal.mem_span_singleton_self t
  have hv : F v = t^n * A.identityDivisorFrameCoefficient 1 U.1 ξ1 η1 := by
    change A.identityDivisorFrameCoefficient (n+1) U.1 ξN
      (Hom.app (A.identityDivisorOrderMap (Nat.le_add_left 1 n)) U.1 η1) = _
    rw [A.identityDivisor_order_eval_frame (Nat.le_add_left 1 n) U t ξ1 ξN
      (by simpa using! hξ1) hξN]
    simp only [Nat.add_sub_cancel_right]
  have hp' : Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1 s =
      Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1 (ηN-c•v) := by
    rw [_root_.map_sub,Hom.app_smul]
    exact hπ
  have hlead := A.identityDivisor_leadingCoefficient_eq_of_principalParts_eq
    (n+1) (Nat.zero_lt_succ n) U V hpre t ht ξN hξN s (ηN-c•v) hp'
  change F ηN = 1 at hηN
  have heF : F (ηN-c•v) =
      1 - c * (t^n * A.identityDivisorFrameCoefficient 1 U.1 ξ1 η1) := by
    rw [_root_.map_sub,_root_.map_smul,hηN,hv]
    rfl
  change ε (F s) = 1
  calc
    ε (F s) = ε (F (ηN-c•v)) := hlead
    _ = 1 := by
      rw [heF]
      simp only [map_sub,map_mul,map_pow,ht,zero_pow (Nat.ne_of_gt hnpos),
        mul_zero,zero_mul,map_one,sub_zero]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_corrected_principalPart_leading_one
