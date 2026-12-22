import RequestProject.Vasiu.OriginalDivisorFiltrationFrameReadback
import RequestProject.Vasiu.DualPrecomposeRegularInjective
import RequestProject.Vasiu.IdentityChartAugmentation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Leading-pole coefficient kernel on an actual identity chart.
This is an exact statement about original CHART sections, not yet about
lifting a global section over the whole family carrier. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Force the coefficient to live in the actual STRUCTURE RING, rather than
letting elaboration infer the additively presented sections of the unit module. -/
def identityDivisorFrameCoefficient (n : ℕ) (U : A.carrier.Opens)
    (ξ : Γ((A.one.ker ^ n).toModules,U))
    (s : Γ(A.identityDivisorModule n,U)) : Γ(A.carrier,U) := s.eval ξ

/-- In shared equation frames, the actual adjacent pole inclusion multiplies
its dual coordinate by t. This is independent of any chosen multiplication. -/
theorem identityDivisor_adjacent_eval_frame (n : ℕ)
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ξn : Γ((A.one.ker ^ n).toModules,U.1))
    (ξnext : Γ((A.one.ker ^ (n+1)).toModules,U.1))
    (hξn : Hom.app (A.one.ker ^ n).toModulesι U.1 ξn = t^n)
    (hξnext : Hom.app (A.one.ker ^ (n+1)).toModulesι U.1 ξnext = t^(n+1))
    (s : Γ(A.identityDivisorModule n,U.1)) :
    A.identityDivisorFrameCoefficient (n+1) U.1 ξnext
      (Hom.app (A.identityDivisorOrderMap (Nat.le_succ n)) U.1 s) =
      t * A.identityDivisorFrameCoefficient n U.1 ξn s := by
  change (show Γ(A.carrier,U.1) from
    s.eval (Hom.app (A.identityIdealPowerOrderMap (Nat.le_succ n)) U.1 ξnext)) =
    t * (show Γ(A.carrier,U.1) from s.eval ξn)
  rw [A.identityIdealPowerOrderMap_frame (Nat.le_succ n) U t ξn ξnext hξn hξnext]
  have he : n.succ - n = 1 := by omega
  rw [he,pow_one]
  exact (s.eval).map_smul t ξn

/-- The augmentation of the top dual coordinate vanishes exactly when the
actual chart section comes from one lower pole order. The coefficient map is
the real identity-section augmentation, with its equality-open transport. -/
theorem identityDivisor_leading_coefficient_zero_iff_local_order_image
    (n : ℕ) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξn : Γ((A.one.ker ^ n).toModules,U.1)) (hframe : IsFrameOn ξn U.1)
    (ξnext : Γ((A.one.ker ^ (n+1)).toModules,U.1))
    (hnextframe : IsFrameOn ξnext U.1)
    (hξn : Hom.app (A.one.ker ^ n).toModulesι U.1 ξn = t^n)
    (hξnext : Hom.app (A.one.ker ^ (n+1)).toModulesι U.1 ξnext = t^(n+1))
    (s : Γ(A.identityDivisorModule (n+1),U.1)) :
    IdentityChart.augmentationRingHom A.one U V hpre (A.identityDivisorFrameCoefficient (n+1) U.1 ξnext s) = 0 ↔
      ∃ a : Γ(A.identityDivisorModule n,U.1),
        Hom.app (A.identityDivisorOrderMap (Nat.le_succ n)) U.1 a = s := by
  let ε := IdentityChart.augmentationRingHom A.one U V hpre
  have hker : RingHom.ker ε = Ideal.span {t} := by
    rw [IdentityChart.augmentationRingHom_ker,hI]
  have ht : ε t = 0 := by
    apply RingHom.mem_ker.mp
    rw [hker]
    exact Ideal.mem_span_singleton_self t
  constructor
  · intro hs
    have hmem : A.identityDivisorFrameCoefficient (n+1) U.1 ξnext s ∈ Ideal.span {t} := by
      rw [← hker]
      exact RingHom.mem_ker.mpr hs
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hmem
    let a : Γ(A.identityDivisorModule n,U.1) := r • dualFrame ξn hframe
    have ha : A.identityDivisorFrameCoefficient n U.1 ξn a = r := by
      calc
        _ = r * (show Γ(A.carrier,U.1) from localHomEval (dualFrame ξn hframe) ξn) :=
          localHomEval_smul r (dualFrame ξn hframe) ξn
        _ = r * 1 := congrArg (fun v : Γ(A.carrier,U.1) => r*v)
          (dualFrame_eval_frame ξn hframe)
        _ = r := mul_one r
    refine ⟨a,?_⟩
    apply dual_eval_frame_injective ξnext hnextframe
    change A.identityDivisorFrameCoefficient (n+1) U.1 ξnext
      (Hom.app (A.identityDivisorOrderMap (Nat.le_succ n)) U.1 a) =
      A.identityDivisorFrameCoefficient (n+1) U.1 ξnext s
    rw [A.identityDivisor_adjacent_eval_frame n U t ξn ξnext hξn hξnext,ha]
    exact (mul_comm t r).trans hr
  · rintro ⟨a,rfl⟩
    rw [A.identityDivisor_adjacent_eval_frame n U t ξn ξnext hξn hξnext]
    change ε (t * A.identityDivisorFrameCoefficient n U.1 ξn a) = 0
    rw [map_mul,ht,zero_mul]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_adjacent_eval_frame
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_leading_coefficient_zero_iff_local_order_image
