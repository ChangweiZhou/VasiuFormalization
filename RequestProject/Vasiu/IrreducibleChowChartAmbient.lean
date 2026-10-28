import RequestProject.Vasiu.FiniteChartProperAmbient

/-! Actual finite Chow chart input and its proper product ambient, all
produced from one irreducible qcqs finitely presented scheme over a
noetherian ring. Neither the whole X nor its graph closure is asserted
proper over the base here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [IrreducibleSpace X]
  (p : X ⟶ Spec (.of R)) [QuasiCompact p] [QuasiSeparated p]
  [LocallyOfFinitePresentation p]

theorem irreducible_exists_chow_chart_ambient :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.affineOpens)
      (Z : ι → Scheme.{u}) (j : ∀ i, (U i).1.toScheme ⟶ Z i)
      (q : ∀ i, Z i ⟶ Spec (.of R))
      (P : Scheme.{u}) (pP : P ⟶ Spec (.of R))
      (d : (finiteChartCommonOpen (fun i => (U i).1)).toScheme ⟶ P)
      (ρ : ∀ i, P ⟶ Z i),
      (∀ i, ((U i).1 : Set X).Nonempty) ∧ (⨆ i, (U i).1) = ⊤ ∧
      IsDominant (finiteChartCommonOpen (fun i => (U i).1)).ι ∧
      QuasiCompact (finiteChartCommonOpen (fun i => (U i).1)).ι ∧
      (∀ i, IsOpenImmersion (j i) ∧ IsProper (q i) ∧
        LocallyOfFinitePresentation (q i) ∧ j i ≫ q i = (U i).1.ι ≫ p) ∧
      IsProper pP ∧ d ≫ pP = (finiteChartCommonOpen (fun i => (U i).1)).ι ≫ p ∧
      ∀ i, ρ i ≫ q i = pP ∧
        d ≫ ρ i = finiteChartCommonInclusion (fun i => (U i).1) i ≫ j i := by
  obtain ⟨ι,hι,U,Z,j,q,hne,hcov,hdense,hcharts⟩ :=
    irreducible_exists_finite_affine_compactifications p
  letI : Fintype ι := hι
  obtain ⟨P,pP,d,ρ,hproper,hbase,hlegs⟩ := exists_finiteChart_proper_ambient p
    (fun i => (U i).1) Z j q (fun i => (hcharts i).2.1) (fun i => (hcharts i).2.2.2)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := {}
  have hqc : QuasiCompact (finiteChartCommonOpen (fun i => (U i).1)).ι := inferInstance
  exact ⟨ι,hι,U,Z,j,q,P,pP,d,ρ,hne,hcov,hdense,hqc,hcharts,hproper,hbase,hlegs⟩

end VasiuICM
#print axioms VasiuICM.irreducible_exists_chow_chart_ambient
