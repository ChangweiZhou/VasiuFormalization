import RequestProject.Vasiu.ProjectiveChartOverlapBasicOpen
import RequestProject.Vasiu.ActualChartFunctionFieldBasis

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem chart_overlap_isAffineOpen (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    IsAffineOpen (Proj.basicOpen (P1Grading K) (Xc i) ⊓
      Proj.basicOpen (P1Grading K) (Xc j)) := by
  rw [← chart_coordinate_basicOpen K i j hij]
  exact (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).basicOpen _

theorem chart_overlap_nonempty (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    Nonempty ((Proj.basicOpen (P1Grading K) (Xc i) ⊓
      Proj.basicOpen (P1Grading K) (Xc j)) : (P1Proj K).Opens) := by
  letI := p1_isIntegral K
  let Ui := Proj.basicOpen (P1Grading K) (Xc i)
  let Uj := Proj.basicOpen (P1Grading K) (Xc j)
  have hi : genericPoint (P1Proj K) ∈ Ui :=
    ((genericPoint_spec (P1Proj K)).mem_open_set_iff Ui.isOpen).mpr
      (by simpa using! chart_nonempty K i j hij)
  have hj : genericPoint (P1Proj K) ∈ Uj :=
    ((genericPoint_spec (P1Proj K)).mem_open_set_iff Uj.isOpen).mpr
      (by simpa using! chart_nonempty K j i hij.symm)
  exact ⟨⟨genericPoint (P1Proj K), hi, hj⟩⟩

theorem nonempty_chart_overlap_preimage (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) [Surjective g]
    (i j : Fin 2) (hij : i ≠ j) :
    Nonempty (g ⁻¹ᵁ (Proj.basicOpen (P1Grading K) (Xc i) ⊓
      Proj.basicOpen (P1Grading K) (Xc j))) := by
  let O : (P1Proj K).Opens := Proj.basicOpen (P1Grading K) (Xc i) ⊓
    Proj.basicOpen (P1Grading K) (Xc j)
  have hn : Nonempty O := chart_overlap_nonempty K i j hij
  obtain ⟨y⟩ := hn
  obtain ⟨x,hx⟩ := g.surjective y.1
  exact ⟨⟨x, by change g x ∈ O; rw [hx]; exact y.2⟩⟩

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chart_overlap_isAffineOpen
#print axioms VasiuICM.ProjectiveLine.chart_overlap_nonempty
#print axioms VasiuICM.ProjectiveLine.nonempty_chart_overlap_preimage
