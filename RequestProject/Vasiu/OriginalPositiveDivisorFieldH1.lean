import RequestProject.Vasiu.PositiveDivisorOverlapDifference
import RequestProject.Vasiu.OriginalIdentityDivisorAffineH1
import RequestProject.Vasiu.OriginalBoundaryNumericalSurjective
import RequestProject.Vasiu.SuppliedChartBoundaryPairedWeightedReadback
import RequestProject.Vasiu.IdentityInfinityChartOffIdentity
import RequestProject.Vasiu.MayerVietorisSectionExact

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native H'1 vanishing for the ORIGINAL positive identity divisor over an
arbitrary field. The actual finite map, chart, frame, numerical surjectivity,
off-identity overlap, affine H1, and every cochain coboundary are produced.
No PP acyclicity, blanket Ext-forget injectivity, or H1 premise is assumed.
Only positive orders n+1 occur: no vanishing claim is made for O_X itself. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K
local instance : HasExt.{u}
    (Sheaf (_root_.Opens.grothendieckTopology A.carrier) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt A.carrier.toTopCat

theorem identityDivisorModule_field_H1_subsingleton (n : ℕ) :
    Subsingleton (((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
      (A.identityDivisorModule (n+1))).H' 1 ⊤) := by
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨V₀,U₀',hs,hUV,hpre,τ,hτ,hIdeal⟩ := A.exists_identity_cartier_affineChart s
  obtain ⟨g,hf,hsurj,hbase,hgeneric,halign,horigin,hfin,hsep,hread⟩ :=
    A.exists_suppliedChart_boundary_paired_weighted_readback
      s U₀' V₀ hUV hpre hs τ hτ hIdeal
  letI := hf
  letI := hsurj
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  obtain ⟨ω,hω⟩ := A.exists_global_differential_frame
  have hSurj := A.originalBoundary_numerical_surjective
    s U₀' V₀ hUV hpre hs τ hτ hIdeal ω hω g hbase halign hsep n
  let U := g ⁻¹ᵁ ProjectiveLine.U₀ K
  let V := g ⁻¹ᵁ ProjectiveLine.U₁ K
  have hOff : ∀ p ∈ sourceChartOverlap K g, p ∉ Set.range A.one.base := by
    intro p hp
    exact A.infinityChart_preimage_off_identity g s horigin p hp.2
  have hdiff := A.identityDivisor_overlap_difference_of_numerical_surjective
    ω hω g hbase hsep n hOff hSurj
  obtain ⟨hU,hV,hcover⟩ := finite_preimage_standardCharts K g
  let F := (SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
    (A.identityDivisorModule (n+1))
  letI : Subsingleton (F.H' 1 U) := A.identityDivisorModule_affineH1_subsingleton (n+1) hU
  letI : Subsingleton (F.H' 1 V) := A.identityDivisorModule_affineH1_subsingleton (n+1) hV
  letI : Subsingleton (F.H' 1 (_root_.Opens.mayerVietorisSquare U V).X₂) :=
    A.identityDivisorModule_affineH1_subsingleton (n+1) hU
  letI : Subsingleton (F.H' 1 (_root_.Opens.mayerVietorisSquare U V).X₃) :=
    A.identityDivisorModule_affineH1_subsingleton (n+1) hV
  have hclass := mayerVietorisSectionClass_surjective (_root_.Opens.mayerVietorisSquare U V) F
  have hz : ∀ c : Γ(A.identityDivisorModule (n+1),U ⊓ V),
      mayerVietorisSectionClass (_root_.Opens.mayerVietorisSquare U V) F c = 0 := by
    intro c
    exact (mayerVietorisSectionClass_eq_zero_iff
      (_root_.Opens.mayerVietorisSquare U V) F c).mpr (hdiff c)
  have hsub : Subsingleton (F.H' 1 (U ⊔ V)) := by
    constructor
    intro a b
    obtain ⟨c,rfl⟩ := hclass a
    obtain ⟨d,rfl⟩ := hclass b
    exact (hz c).trans (hz d).symm
  change Subsingleton (F.H' 1 ⊤)
  exact hcover ▸ hsub

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorModule_field_H1_subsingleton
