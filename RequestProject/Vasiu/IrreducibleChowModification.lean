import RequestProject.Vasiu.IrreducibleChowChartAmbient
import RequestProject.Vasiu.GraphClosureFactorImmersion
import RequestProject.Vasiu.RelativeGraphClosureSurjective

/-! An actual Chow-type modification of ONE irreducible separated qcqs
finitely presented scheme over a noetherian coefficient ring. The source
has a proper surjective map to the ORIGINAL X and a quasi-compact immersion
into a produced proper ambient. Its own properness over the base is NOT
asserted; that is a separate eventual-properness step. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [IrreducibleSpace X]
  (p : X ⟶ Spec (.of R)) [QuasiCompact p] [IsSeparated p]
  [LocallyOfFinitePresentation p]

theorem irreducible_exists_chow_modification :
    ∃ (Y P : Scheme.{u}) (π : Y ⟶ X) (k : Y ⟶ P) (pP : P ⟶ Spec (.of R)),
      IsProper π ∧ Surjective π ∧ IsImmersion k ∧ QuasiCompact k ∧
      IsProper pP ∧ π ≫ p = k ≫ pP ∧
      QuasiCompact (π ≫ p) ∧ IsSeparated (π ≫ p) ∧
      LocallyOfFinitePresentation (π ≫ p) := by
  obtain ⟨ι,hι,U,Z,j,q,P,pP,d,ρ,hne,hcover,hdense,hWqc,hcharts,hproper,hd,hlegs⟩ :=
    irreducible_exists_chow_chart_ambient p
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
  haveI : QuasiCompact (k ≫ pP) := by
    rw [← hover]
    infer_instance
  have hkqc : QuasiCompact k := QuasiCompact.of_comp k pP
  have hfp : LocallyOfFinitePresentation (π ≫ p) := by
    constructor
    intro V hV T hT hTV
    letI : IsNoetherianRing Γ(Spec (.of R),V) :=
      IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
    exact RingHom.FinitePresentation.of_finiteType.mp ((π ≫ p).finiteType_appLE hV hT hTV)
  exact ⟨relativeGraphClosure p pP W d hd,P,π,k,pP,inferInstance,
    relativeGraphClosureProjection_surjective p pP W d hd,himm,hkqc,hproper,hover,
    inferInstance,inferInstance,hfp⟩

end VasiuICM
#print axioms VasiuICM.irreducible_exists_chow_modification
