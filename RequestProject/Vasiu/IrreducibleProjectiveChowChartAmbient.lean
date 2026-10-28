import RequestProject.Vasiu.FiniteProjectiveAmbientDiagonal
import RequestProject.Vasiu.FiniteChartProperAmbient
import RequestProject.Vasiu.IrreducibleFiniteFinProjectiveChartClosures

/-! The original irreducible scheme's produced Chow chart ambient, retaining
the actual iterated-product projective embedding and all original diagonal legs. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [IrreducibleSpace X]
  (p : X ⟶ Spec (.of R)) [QuasiCompact p] [QuasiSeparated p]
  [LocallyOfFinitePresentation p]

theorem irreducible_exists_projective_chow_chart_ambient :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.affineOpens)
      (Z : ι → Scheme.{u}) (j : ∀ i, (U i).1.toScheme ⟶ Z i)
      (q : ∀ i, Z i ⟶ Spec (.of R))
      (P : Scheme.{u}) (pP : P ⟶ Spec (.of R))
      (d : (finiteChartCommonOpen (fun i => (U i).1)).toScheme ⟶ P)
      (ρ : ∀ i, P ⟶ Z i)
      (κ : Type) (_ : Fintype κ) (_ : Nonempty κ)
      (cP : P ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R)),
      (∀ i, ((U i).1 : Set X).Nonempty) ∧ (⨆ i, (U i).1) = ⊤ ∧
      IsDominant (finiteChartCommonOpen (fun i => (U i).1)).ι ∧
      QuasiCompact (finiteChartCommonOpen (fun i => (U i).1)).ι ∧
      (∀ i, IsOpenImmersion (j i) ∧ IsProper (q i) ∧
        LocallyOfFinitePresentation (q i) ∧ j i ≫ q i = (U i).1.ι ≫ p) ∧
      IsProper pP ∧ IsClosedImmersion cP ∧
      cP ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = pP ∧
      d ≫ pP = (finiteChartCommonOpen (fun i => (U i).1)).ι ≫ p ∧
      ∀ i, ρ i ≫ q i = pP ∧
        d ≫ ρ i = finiteChartCommonInclusion (fun i => (U i).1) i ≫ j i := by
  obtain ⟨ι,hι,U,n,Z,j,c,q,hne,hcov,hdense,hcharts⟩ :=
    FiniteCoordinate.irreducible_exists_finite_fin_projective_chart_closures p
  letI : Fintype ι := hι
  let W := finiteChartCommonOpen (fun i => (U i).1)
  let a := fun i => finiteChartCommonInclusion (fun i => (U i).1) i ≫ j i
  have ha (i : ι) : a i ≫ q i = W.ι ≫ p := by
    dsimp only [a]
    rw [Category.assoc,(hcharts i).2.2.2.2.1,← Category.assoc,finiteChartCommonInclusion_ι]
  obtain ⟨P,pP,d,ρ,κ,hκ,hκne,cP,hproper,hcP,hcbase,hbase,hlegs⟩ :=
    exists_finite_projective_ambient_diagonal (W.ι ≫ p) Z q a
      (fun i => Option (Fin (n i))) c
      (fun i => (hcharts i).2.2.1) ha
      (fun i => (hcharts i).2.1) (fun i => (hcharts i).2.2.2.2.2.symm)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := {}
  have hqc : QuasiCompact W.ι := inferInstance
  refine ⟨ι,hι,U,Z,j,q,P,pP,d,ρ,κ,hκ,hκne,cP,hne,hcov,hdense,hqc,?_,
    hproper,hcP,hcbase,hbase,hlegs⟩
  intro i
  rcases hcharts i with ⟨hj,hc,hq,hfp,hfac,hcq⟩
  exact ⟨hj,hq,hfp,hfac⟩

end VasiuICM
#print axioms VasiuICM.irreducible_exists_projective_chow_chart_ambient
