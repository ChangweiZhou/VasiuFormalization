import RequestProject.Vasiu.OriginalIdentityComplementFractions
import RequestProject.Vasiu.OriginalOrderThreeFrameCoordinates
import RequestProject.Vasiu.ModuleLocalHomGluing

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

/-- A regular function on the actual identity complement extends with some
finite pole order. Only the shared identity chart is affine; the complement
is not assumed affine. The extension retains the literal original function. -/
theorem identityComplement_exists_bounded_pole_extension
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (s : Γ(A.carrier,A.identityComplement)) :
    ∃ (n : ℕ) (z : Γ(A.identityDivisorModule n,⊤)),
      (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op z =
        Hom.app (A.unitToIdentityDivisor n) A.identityComplement s := by
  obtain ⟨n,a,ha⟩ := A.identityComplement_exists_local_fraction U t hI s
  let M := A.identityDivisorModule n
  let η : Γ(M,U.1) := dualFrame (ξ n) (hξ n)
  let μ := A.unitToIdentityDivisor n
  have hu : Hom.app μ U.1 (1 : Γ(A.carrier,U.1)) = t^n • η := by
    apply dual_eval_frame_injective (ξ n) (hξ n)
    change A.identityDivisorFrameCoefficient n U.1 (ξ n)
      (Hom.app μ U.1 (1 : Γ(A.carrier,U.1))) =
        (show Γ(A.carrier,U.1) from localHomEval (t^n • η) (ξ n))
    rw [A.identityDivisor_unit_frameCoefficient n U.1 t (ξ n) (he n),
      localHomEval_smul,dualFrame_eval_frame]
    change t^n = t^n * (1 : Γ(A.carrier,U.1))
    exact (mul_one _).symm
  let W := U.1 ⊓ A.identityComplement
  have hWB : W ≤ A.carrier.basicOpen t := by
    rw [← A.identityComplement_inter_eq_basicOpen U t hI]
  have hf : A.carrier.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op a =
      (A.carrier.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op t)^n *
      A.carrier.presheaf.map (homOfLE (show W ≤ A.identityComplement from inf_le_right)).op s := by
    have hh := congrArg (A.carrier.presheaf.map (homOfLE hWB).op) ha
    simpa only [map_mul,map_pow,← ConcreteCategory.comp_apply,← Functor.map_comp] using! hh
  have huW : Hom.app μ W (1 : Γ(A.carrier,W)) =
      (A.carrier.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op t)^n •
        M.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op η := by
    have hh := congrArg (M.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op) hu
    have hn := ConcreteCategory.congr_hom
      ((Hom.mapPresheaf μ).naturality (homOfLE (show W ≤ U.1 from inf_le_left)).op)
      (1 : Γ(A.carrier,U.1))
    change Hom.app μ W (A.carrier.presheaf.map
      (homOfLE (show W ≤ U.1 from inf_le_left)).op (1 : Γ(A.carrier,U.1))) =
      M.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op
        (Hom.app μ U.1 (1 : Γ(A.carrier,U.1))) at hn
    have hn' : M.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op
        (Hom.app μ U.1 (1 : Γ(A.carrier,U.1))) = Hom.app μ W (1 : Γ(A.carrier,W)) := by
      simpa only [map_one] using! hn.symm
    rw [hn',M.map_smul,map_pow] at hh
    exact hh
  have hab : M.presheaf.map (homOfLE (show W ≤ U.1 from inf_le_left)).op (a • η) =
      M.presheaf.map (homOfLE (show W ≤ A.identityComplement from inf_le_right)).op
        (Hom.app μ A.identityComplement s) := by
    have hn := ConcreteCategory.congr_hom
      ((Hom.mapPresheaf μ).naturality
        (homOfLE (show W ≤ A.identityComplement from inf_le_right)).op) s
    change Hom.app μ W (A.carrier.presheaf.map
      (homOfLE (show W ≤ A.identityComplement from inf_le_right)).op s) =
      M.presheaf.map (homOfLE (show W ≤ A.identityComplement from inf_le_right)).op
        (Hom.app μ A.identityComplement s) at hn
    rw [← hn,M.map_smul,hf]
    let r : Γ(A.carrier,W) := A.carrier.presheaf.map
      (homOfLE (show W ≤ A.identityComplement from inf_le_right)).op s
    have hr : Hom.app μ W r = r • Hom.app μ W (1 : Γ(A.carrier,W)) := by
      simpa only [smul_eq_mul,mul_one] using! Hom.app_smul μ r (1 : Γ(A.carrier,W))
    rw [hr,huW,smul_smul,mul_comm]
  obtain ⟨z,hzU,hzC⟩ := ModuleLocalGlue.pair_glue M
    (show U.1 ≤ ⊤ from le_top) (show A.identityComplement ≤ ⊤ from le_top)
    (by rw [A.identityComplement_cover U.1 hpre])
    (a • η) (Hom.app μ A.identityComplement s) hab
  exact ⟨n,z,hzC⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_exists_bounded_pole_extension
