import RequestProject.Vasiu.OriginalDivisorEvalProduct
import RequestProject.Vasiu.OriginalFilteredWeierstrassRelation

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
  [SmoothOfRelativeDimension 1 A.hom]

/-- Evaluating an ACTUAL local filtered section relation in SAME Cartier
frames gives its scalar weighted relation. Coefficients enter by the literal
structural appLE map Γ(S,top) → Γ(A,U). This lemma does not assume that a
supplied local relation has already been obtained by restricting M174. -/
theorem identityDivisor_local_filtered_scalar_relation
    (U : A.carrier.affineOpens)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (ξ : (k : ℕ) → Γ((A.one.ker ^ k).toModules,U.1))
    (hξ : ∀ k, IsFrameOn (ξ k) U.1)
    (he : ∀ k, Hom.app (A.one.ker ^ k).toModulesι U.1 (ξ k) = t^k)
    (x : Γ(A.identityDivisorModule 2,U.1))
    (y : Γ(A.identityDivisorModule 3,U.1))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel :
      (A.identityDivisorBilinearProduct 3 3).app U.1 le_top y y -
        (A.identityDivisorBilinearProduct 2 4).app U.1 le_top x
          ((A.identityDivisorBilinearProduct 2 2).app U.1 le_top x x) =
      (((((A.hom.appLE ⊤ U.1 (by simp)).hom a6) •
          Hom.app (A.unitToIdentityDivisor 6) U.1 (1 : Γ(A.carrier,U.1)) +
        ((A.hom.appLE ⊤ U.1 (by simp)).hom a4) •
          Hom.app (A.identityDivisorOrderMap (show 2 ≤ 6 by omega)) U.1 x) +
        ((A.hom.appLE ⊤ U.1 (by simp)).hom a3) •
          Hom.app (A.identityDivisorOrderMap (show 3 ≤ 6 by omega)) U.1 y) +
        ((A.hom.appLE ⊤ U.1 (by simp)).hom a2) •
          Hom.app (A.identityDivisorOrderMap (show 4 ≤ 6 by omega)) U.1
            ((A.identityDivisorBilinearProduct 2 2).app U.1 le_top x x)) +
        ((A.hom.appLE ⊤ U.1 (by simp)).hom a1) •
          Hom.app (A.identityDivisorOrderMap (show 5 ≤ 6 by omega)) U.1
            ((A.identityDivisorBilinearProduct 2 3).app U.1 le_top x y)) :
    let ρ := (A.hom.appLE ⊤ U.1 (by simp)).hom
    let X := A.identityDivisorFrameCoefficient 2 U.1 (ξ 2) x
    let Y := A.identityDivisorFrameCoefficient 3 U.1 (ξ 3) y
    Y^2 - X^3 = (((ρ a6 * t^6 + ρ a4 * (t^4 * X)) +
      ρ a3 * (t^3 * Y)) + ρ a2 * (t^2 * X^2)) + ρ a1 * (t * (X*Y)) := by
  let F (k : ℕ) := A.identityDivisorFrameCoefficientLinear k U.1 (ξ k)
  have hp (m n : ℕ) (s : Γ(A.identityDivisorModule m,U.1))
      (z : Γ(A.identityDivisorModule n,U.1)) :
      F (m+n) ((A.identityDivisorBilinearProduct m n).app U.1 le_top s z) = F m s * F n z :=
    A.identityDivisor_product_frameCoefficient m n U.1 t ht
      (ξ m) (hξ m) (ξ n) (hξ n) (ξ (m+n)) (hξ (m+n)) (he m) (he n) (he (m+n)) s z
  have ho {m n : ℕ} (h : m ≤ n) (s : Γ(A.identityDivisorModule m,U.1)) :
      F n (Hom.app (A.identityDivisorOrderMap h) U.1 s) = t^(n-m) * F m s :=
    A.identityDivisor_order_eval_frame h U t (ξ m) (ξ n) (he m) (he n) s
  have hu : F 6 (Hom.app (A.unitToIdentityDivisor 6) U.1 (1 : Γ(A.carrier,U.1))) = t^6 := by
    change (show Γ(A.carrier,U.1) from localHomEval
      (Hom.app (unitToLocalHom (A.one.ker ^ (6 : ℕ)).toModulesι) U.1
        (1 : Γ(A.carrier,U.1))) (ξ 6)) = t^6
    rw [unitToLocalHom_app_one_eval,he]
  have hh := congrArg (F 6) hrel
  simp only [map_sub,map_add,_root_.map_smul,smul_eq_mul,ho,hu] at hh
  rw [hp 3 3, hp 2 4, hp 2 2, hp 2 3] at hh
  dsimp only [F,identityDivisorFrameCoefficientLinear] at hh
  dsimp only
  simpa only [Nat.reduceSub,pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using! hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_local_filtered_scalar_relation
