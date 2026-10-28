import RequestProject.Vasiu.IrreducibleProjectiveChowChartAmbient
import RequestProject.Vasiu.GraphClosureFactorImmersion
import RequestProject.Vasiu.RelativeGraphClosureSurjective
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A produced projective Chow cover of the ORIGINAL proper irreducible
scheme. Properness of the original structure is used explicitly to make the
SAME graph-closure immersion into its produced ambient closed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [IrreducibleSpace X]
  (p : X ⟶ Spec (.of R)) [IsProper p] [LocallyOfFinitePresentation p]

theorem irreducible_proper_exists_projective_chow_modification :
    ∃ (Y P : Scheme.{u}) (π : Y ⟶ X) (k : Y ⟶ P) (pP : P ⟶ Spec (.of R))
      (κ : Type) (_ : Fintype κ) (_ : Nonempty κ)
      (cP : P ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R)),
      IsProper π ∧ Surjective π ∧ IsClosedImmersion k ∧ IsClosedImmersion cP ∧
      IsProper pP ∧ π ≫ p = k ≫ pP ∧
      cP ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = pP := by
  obtain ⟨ι,hι,U,Z,j,q,P,pP,d,ρ,κ,hκ,hκne,cP,
    hne,hcover,hdense,hWqc,hcharts,hproper,hcP,hcbase,hd,hlegs⟩ :=
    irreducible_exists_projective_chow_chart_ambient p
  letI : Fintype ι := hι
  let W := finiteChartCommonOpen (fun i => (U i).1)
  letI : QuasiCompact W.ι := hWqc
  letI : IsDominant W.ι := hdense
  letI : IsProper pP := hproper
  letI : ∀ i, IsOpenImmersion (j i) := fun i => (hcharts i).1
  letI : ∀ i, IsSeparated (q i) := fun i => by
    letI : IsProper (q i) := (hcharts i).2.1
    infer_instance
  have hWU (i : ι) : W ≤ (U i).1 := Finset.inf_le (Finset.mem_univ i)
  have himm := relativeGraphClosure_factor_isImmersion_of_chart_cover
    p pP W d hd (fun i => (U i).1) hcover hWU Z j q
    (fun i => (hcharts i).2.2.2) ρ (fun i => (hlegs i).1)
    (fun i => (hlegs i).2)
  let π := relativeGraphClosureProjection p pP W d hd
  let k := relativeGraphClosureToProperFactor p pP W d hd
  have hover : π ≫ p = k ≫ pP := relativeGraphClosure_over p pP W d hd
  letI : IsImmersion k := himm
  letI : IsProper (k ≫ pP) := by
    rw [← hover]
    infer_instance
  letI : IsProper k := IsProper.of_comp k pP
  have hkclosed : IsClosedImmersion k :=
    (IsClosedImmersion.iff_isProper_and_mono k).mpr ⟨inferInstance,inferInstance⟩
  exact ⟨relativeGraphClosure p pP W d hd,P,π,k,pP,κ,hκ,hκne,cP,
    inferInstance,relativeGraphClosureProjection_surjective p pP W d hd,
    hkclosed,hcP,hproper,hover,hcbase⟩

end VasiuICM
#print axioms VasiuICM.irreducible_proper_exists_projective_chow_modification
