import RequestProject.Audit.TrivialAE3Model
import RequestProject.Conditional.AE3SourceBaseAmalgam

/-!
# P1 source-base pairwise overlap regression

This regression checks the additive P1 migration checkpoint: the pairwise
ambient is the canonical base change of the actual AE.3 ambient group to
`R/(Iᵢ + Iⱼ)`, and subgroup equality is still equality of actual Hopf closed
subgroups.  It deliberately uses whole subgroups only as a carrier witness;
no reduced-fibre or reductivity conclusion is introduced.
-/

namespace Moonenv.P1SourceBaseRegression

open VasiuICM
open VasiuICM.QuotientBaseGeometry
open VasiuICM.VasiuAE3ActualSourceData

noncomputable def trivialSourceBaseOverlap
    (i j : Moonenv.TrivialAE3Model.trivialAE3Source.Index) :
    AE3SourceBasePairwiseOverlap Moonenv.TrivialAE3Model.trivialAE3Source i j where
  leftGroup := AffineGroupHopf.ClosedSubgroup.whole _
  rightGroup := AffineGroupHopf.ClosedSubgroup.whole _

theorem source_base_is_canonical (i j : Moonenv.TrivialAE3Model.trivialAE3Source.Index) :
    (trivialSourceBaseOverlap i j).leftGroup =
      (trivialSourceBaseOverlap i j).rightGroup := by
  exact (trivialSourceBaseOverlap i j).eq_of_ideal_eq rfl

theorem source_base_points_respect_equality
    (i j : Moonenv.TrivialAE3Model.trivialAE3Source.Index)
    (A : Type) [CommRing A]
    [Algebra (Moonenv.TrivialAE3Model.trivialAE3Source.SourceOverlapBase i j) A] :
    (trivialSourceBaseOverlap i j).leftGroup.points A =
      (trivialSourceBaseOverlap i j).rightGroup.points A := by
  exact (trivialSourceBaseOverlap i j).points_eq_of_eq
    (source_base_is_canonical i j) A

theorem source_base_reduction_respects_equality
    (i j : Moonenv.TrivialAE3Model.trivialAE3Source.Index) :
    (trivialSourceBaseOverlap i j).leftReducedGroup =
      (trivialSourceBaseOverlap i j).rightReducedGroup := by
  exact (trivialSourceBaseOverlap i j).reduced_groups_eq_of_eq
    (source_base_is_canonical i j)

theorem source_base_diagram_uses_component_quotients
    (i : Moonenv.TrivialAE3Model.trivialAE3Source.Index) :
    (Moonenv.TrivialAE3Model.trivialAE3Source.sourceBaseFiniteAffineAmalgamDiagram).Local i =
      Moonenv.TrivialAE3Model.trivialAE3Source.ComponentBase i :=
  Moonenv.TrivialAE3Model.trivialAE3Source.sourceBaseDiagram_local_base i

theorem source_base_diagram_uses_pairwise_quotients
    (i j : Moonenv.TrivialAE3Model.trivialAE3Source.Index) :
  (Moonenv.TrivialAE3Model.trivialAE3Source.sourceBaseFiniteAffineAmalgamDiagram).Overlap i j =
      Moonenv.TrivialAE3Model.trivialAE3Source.OverlapBase i j :=
  Moonenv.TrivialAE3Model.trivialAE3Source.sourceBaseDiagram_overlap_base i j

noncomputable def trivialComponentFamily :
    ComponentIdealFamily Moonenv.TrivialAE3Model.Base PUnit :=
  ComponentIdealFamily.bot Moonenv.TrivialAE3Model.Base PUnit

theorem source_base_family_diagram_has_component_base :
    (componentIdealFamilyFiniteAffineAmalgamDiagram trivialComponentFamily).Local PUnit.unit =
      QuotientBaseGeometry.componentBase trivialComponentFamily.ideal PUnit.unit :=
  rfl

theorem source_base_family_diagram_has_overlap_base :
    (componentIdealFamilyFiniteAffineAmalgamDiagram trivialComponentFamily).Overlap
        PUnit.unit PUnit.unit =
      QuotientBaseGeometry.overlapBase trivialComponentFamily.ideal PUnit.unit PUnit.unit :=
  rfl

noncomputable def trivialComponentGroups :
    VasiuICM.VasiuAE3ActualSourceData.ComponentBaseAffineGroupData
      trivialComponentFamily where
  localAffineGroup := fun i =>
    AffineGroupHopf.trivial
      (QuotientBaseGeometry.componentBase trivialComponentFamily.ideal i)

theorem source_base_local_groups_have_pairwise_carriers :
    Nonempty
      (AffineGroupHopf.{0, 0}
        (QuotientBaseGeometry.overlapBase trivialComponentFamily.ideal PUnit.unit PUnit.unit)) :=
  ⟨trivialComponentGroups.leftOverlapBaseChange PUnit.unit PUnit.unit⟩

end Moonenv.P1SourceBaseRegression
