import RequestProject.Vasiu.CechH1TwoOpenPatching
import RequestProject.Vasiu.OriginalPositiveDivisorFieldH1
import RequestProject.Vasiu.OriginalFiniteSeparatingParameter

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-!  Every Cech 1-cocycle of the ORIGINAL
positive identity-divisor sheaf is a coboundary on its requested cover.
The two affine opens, affine localization/refinability, and overlap splitting
are produced. Covers need not be finite or affine, so this includes the
produced finite affine Cech cover used in the relative problem.
No perfectness assumption and no surjectivity onto all C1 are asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Projective ArithCoh.SheafCoh
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (ProjectiveLine.P1Proj K) := ProjectiveLine.p1_isIntegral K
local instance : HasExt.{u}
    (Sheaf (_root_.Opens.grothendieckTopology A.carrier) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt A.carrier.toTopCat

theorem identityDivisorModule_field_cechH1Trivial (n : ℕ)
    {ι : Type u} (W : ι → A.carrier.Opens) (hW : iSup W = ⊤) :
    CechH1Trivial (X := A.carrier.toTopCat)
      (modAb (A.identityDivisorModule (n+1))) W := by
  classical
  obtain ⟨g,hf,hs,hrest⟩ := A.exists_finite_separating_parameter_with_MV
  letI := hf
  let U := g ⁻¹ᵁ ProjectiveLine.U₀ K
  let V := g ⁻¹ᵁ ProjectiveLine.U₁ K
  obtain ⟨hU,hV,hcover⟩ := ProjectiveLine.finite_preimage_standardCharts K g
  let F := modAb (A.identityDivisorModule (n+1))
  have hrefU : CechRefinable (X := A.carrier.toTopCat) F U :=
    cechRefinable_of_localizesOn hU (A.identityDivisorModule_localizesOn (n+1) hU)
  have hrefV : CechRefinable (X := A.carrier.toTopCat) F V :=
    cechRefinable_of_localizesOn hV (A.identityDivisorModule_localizesOn (n+1) hV)
  have hsub (O : A.carrier.Opens) : O ≤ ⨆ i, W i ⊓ O := by
    intro x hx
    have hxW : x ∈ iSup W := by rw [hW]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hxW
    exact Opens.mem_iSup.mpr ⟨i,hi,hx⟩
  have hcechU : CechH1Trivial F (fun i => W i ⊓ U) :=
    cechH1Trivial_of_cechRefinable F (fun i => W i ⊓ U) U hrefU
      (fun _ => inf_le_right) (hsub U)
  have hcechV : CechH1Trivial F (fun i => W i ⊓ V) :=
    cechH1Trivial_of_cechRefinable F (fun i => W i ⊓ V) V hrefV
      (fun _ => inf_le_right) (hsub V)
  letI : Subsingleton (F.H' 1 ⊤) := A.identityDivisorModule_field_H1_subsingleton n
  have hsubH1 : Subsingleton (F.H' 1 (U ⊔ V)) := by
    rw [hcover]
    infer_instance
  letI := hsubH1
  letI : Subsingleton (F.H' 1 (_root_.Opens.mayerVietorisSquare U V).X₄) := hsubH1
  have hdiff : ∀ d : F.val.obj (op (U ⊓ V)),
      ∃ (a : F.val.obj (op U)) (b : F.val.obj (op V)),
        sres F inf_le_left a - sres F inf_le_right b = d := by
    intro d
    exact (mayerVietorisSectionClass_eq_zero_iff
      (_root_.Opens.mayerVietorisSquare U V) F d).mp (Subsingleton.elim _ _)
  exact cechH1Trivial_of_two_open F W U V (hW.trans hcover.symm)
    hcechU hcechV hdiff

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorModule_field_cechH1Trivial
