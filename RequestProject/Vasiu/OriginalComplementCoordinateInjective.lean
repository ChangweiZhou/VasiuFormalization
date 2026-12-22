import RequestProject.Vasiu.IdentityDivisorOffIdentityCoordinate
import RequestProject.Vasiu.OriginalIdentityComplementFractions
import RequestProject.Vasiu.FramedProjectiveCoordinateRestriction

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

/-- Restriction to the actual identity complement loses no global pole section.
The proof uses the original regular Cartier parameter, not reducedness of the base. -/
theorem identityComplement_coordinate_injective
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (n : ℕ) (ξ : Γ((A.one.ker ^ n).toModules,U.1)) (hξ : IsFrameOn ξ U.1) :
    Function.Injective (A.identityDivisorOffIdentityCoordinate n A.identityComplement
      (fun p hp => hp)) := by
  let M := A.identityDivisorModule n
  let η : Γ(M,U.1) := dualFrame ξ hξ
  have hη : IsFrameOn η U.1 := isFrameOn_dualFrame ξ hξ
  let W := A.carrier.basicOpen t
  have hWC : W ≤ A.identityComplement := by
    dsimp only [W]
    rw [← A.identityComplement_inter_eq_basicOpen U t hI]
    exact inf_le_right
  letI : Algebra Γ(A.carrier,U.1) Γ(A.carrier,W) :=
    (A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le t)).op).hom.toAlgebra
  letI : IsLocalization.Away t Γ(A.carrier,W) := U.2.isLocalization_basicOpen t
  have hr : Function.Injective
      (A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le t)).op) :=
    IsLocalization.injective Γ(A.carrier,W) ((Submonoid.powers_le).mpr ht)
  intro s z hsz
  have hC : M.presheaf.map (homOfLE (show A.identityComplement ≤ ⊤ from le_top)).op s =
      M.presheaf.map (homOfLE le_top).op z :=
    (frameSelfEquiv _ _).symm.injective hsz
  have hW : M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op s =
      M.presheaf.map (homOfLE le_top).op z := by
    have hh := congrArg (M.presheaf.map (homOfLE hWC).op) hC
    simpa only [ModuleLocalGlue.res_comp] using! hh
  have hU : M.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s =
      M.presheaf.map (homOfLE le_top).op z := by
    apply (frameSelfEquiv η hη).symm.injective
    apply hr
    rw [frameCoefficient_global_restrict M (A.carrier.basicOpen_le t) η hη,
      frameCoefficient_global_restrict M (A.carrier.basicOpen_le t) η hη,hW]
  let F : TopCat.Sheaf Ab A.carrier := ⟨M.presheaf,M.isSheaf⟩
  exact F.eq_of_locally_eq₂ (homOfLE (show U.1 ≤ ⊤ from le_top))
    (homOfLE (show A.identityComplement ≤ ⊤ from le_top))
    (by rw [A.identityComplement_cover U.1 hpre]) s z hU hC


end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_coordinate_injective
