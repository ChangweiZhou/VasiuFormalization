import RequestProject.Vasiu.OriginalDifferentialFunctionalDualLattice
import RequestProject.Vasiu.ActualDualLatticeLocalFunctions
import RequestProject.Vasiu.OriginalFunctionalScalarTail
import RequestProject.Vasiu.OriginalTraceCoefficientResidue
import RequestProject.Vasiu.AbelianCurveIntegral
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Every original differential-overlap functional vanishing on the two
actual chart restrictions is a scalar multiple of the SAME raw trace residue.
Whole-chart bases are chosen once from produced finite freeness. All dual
representations, inverse functions, overlap compatibility and global constants
are derived; no perfectness or representation hypothesis is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped BigOperators Matrix
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine LaurentDuality

theorem originalDifferentialFunctional_is_trace_multiple
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = A.hom) :
    letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
    letI := p1_isIntegral K
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    let W := g ⁻¹ᵁ targetOverlap K
    letI := A.hom.sectionsAlgebra W
    letI : Module K Γ(A.hom.kaehler,W) := Module.compHom _ (algebraMap K Γ(A.carrier,W))
    ∀ L : Γ(A.hom.kaehler,W) →ₗ[K] K,
    (∀ s : Γ(A.hom.kaehler,g ⁻¹ᵁ U₀ K),
      L (A.hom.kaehler.presheaf.map (homOfLE (g.preimage_mono
        (show targetOverlap K ≤ U₀ K from inf_le_left))).op s) = 0) →
    (∀ s : Γ(A.hom.kaehler,g ⁻¹ᵁ U₁ K),
      L (A.hom.kaehler.presheaf.map (homOfLE (g.preimage_mono
        (show targetOverlap K ≤ U₁ K from inf_le_right))).op s) = 0) →
    ∃ k : K, L = k • originalPreimageOverlapTraceResidue K A.hom g hg
      (parameterMapDifferentialSheafTrace K A.hom g hg hsep) := by
  classical
  letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  letI := p1_isIntegral K
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  dsimp only
  intro hsep
  let W := g ⁻¹ᵁ targetOverlap K
  letI := A.hom.sectionsAlgebra W
  letI : Module K Γ(A.hom.kaehler,W) := Module.compHom _ (algebraMap K Γ(A.carrier,W))
  intro L hzero hinfty
  letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
  letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  have hfree₀ := whole_chart_finite_free K g 0 1 zero_ne_one_fin2
  have hfree₁ := whole_chart_finite_free K g 1 0 one_ne_zero_fin2
  letI : Module.Finite (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₀ K) := hfree₀.1
  letI : Module.Free (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₀ K) := hfree₀.2
  letI : Module.Finite (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₁ K) := hfree₁.1
  letI : Module.Free (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₁ K) := hfree₁.2
  let ι₀ := Module.Free.ChooseBasisIndex (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₀ K)
  let ι₁ := Module.Free.ChooseBasisIndex (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₁ K)
  let b₀ : Module.Basis ι₀ (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₀ K) :=
    Module.Free.chooseBasis (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₀ K)
  let b₁ : Module.Basis ι₁ (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₁ K) :=
    Module.Free.chooseBasis (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₁ K)
  obtain ⟨d,e₀,e₁,he₀,he₁,p₀,pInf,hrep,hdual⟩ :=
    originalDifferentialFunctional_dualLattice K A.hom g hg ω b₀ b₁ L hzero hinfty
  obtain ⟨f₀,f₁,hcompat,hcoeff⟩ :=
    actualDualLattice_localFunctions K A.hom ω hω g hg
      b₀ (b₁.reindex d) e₀ e₁ he₀ he₁ hsep p₀ pInf hdual
  let T := parameterMapDifferentialSheafTrace K A.hom g hg hsep
  apply A.originalFunctional_scalar_of_compatible_functions ω hω g hg T L f₀ f₁ hcompat
  intro c
  exact (hrep c).trans
    (originalTraceResidue_eq_residuePair_of_coefficient K A.hom g hg T
      (resO (g.preimage_mono inf_le_left) f₀) c
      (A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω)
      (polynomialVector p₀) (e₀.equivFun c) (hcoeff c)).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalDifferentialFunctional_is_trace_multiple

