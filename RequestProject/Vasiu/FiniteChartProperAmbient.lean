import RequestProject.Vasiu.FiniteProperAmbientDiagonal
import RequestProject.Vasiu.IrreducibleFiniteAffineCompactifications

/-! The literal common-open diagonal of a finite family of actual chart
compactifications, in one produced proper ambient over the SAME base. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X S : Scheme.{u}} {ι : Type v} [Fintype ι]
  (p : X ⟶ S) (U : ι → X.Opens)

abbrev finiteChartCommonOpen : X.Opens := Finset.univ.inf U

def finiteChartCommonInclusion (i : ι) : (finiteChartCommonOpen U).toScheme ⟶ (U i).toScheme :=
  X.homOfLE (Finset.inf_le (Finset.mem_univ i))

@[reassoc]
theorem finiteChartCommonInclusion_ι (i : ι) :
    finiteChartCommonInclusion U i ≫ (U i).ι = (finiteChartCommonOpen U).ι :=
  X.homOfLE_ι _

theorem exists_finiteChart_proper_ambient
    (Z : ι → Scheme.{u}) (j : ∀ i, (U i).toScheme ⟶ Z i)
    (q : ∀ i, Z i ⟶ S) (hq : ∀ i, IsProper (q i))
    (hfac : ∀ i, j i ≫ q i = (U i).ι ≫ p) :
    ∃ (P : Scheme.{u}) (pP : P ⟶ S)
      (d : (finiteChartCommonOpen U).toScheme ⟶ P) (ρ : ∀ i, P ⟶ Z i),
      IsProper pP ∧ d ≫ pP = (finiteChartCommonOpen U).ι ≫ p ∧
      ∀ i, ρ i ≫ q i = pP ∧ d ≫ ρ i = finiteChartCommonInclusion U i ≫ j i := by
  apply exists_finite_proper_ambient_diagonal ((finiteChartCommonOpen U).ι ≫ p)
    Z q (fun i => finiteChartCommonInclusion U i ≫ j i) hq
  intro i
  rw [Category.assoc,hfac i,← Category.assoc,finiteChartCommonInclusion_ι]

end VasiuICM
#print axioms VasiuICM.exists_finiteChart_proper_ambient
