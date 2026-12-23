import RequestProject.Conditional.AE3QuotientBase
import RequestProject.Conditional.AE3ComponentGroups
import RequestProject.Conditional.AffineAmalgamatedGroup

/-!
# Source-base AE.3 affine diagram

This is the quotient-base successor of the legacy AE.3 diagram.  Its local
coordinate rings are `R/Iᵢ`, its pairwise overlaps are `R/(Iᵢ+Iⱼ)`, and its
triple overlaps are the canonical quotient-base construction.  Every map is
derived from the quotient universal property; no local group, reductivity, or
descent conclusion is added here.
-/

namespace VasiuICM

universe u uLAG

open QuotientBaseGeometry

namespace VasiuAE3ActualSourceData

variable (D : VasiuAE3ActualSourceData.{u})

variable {R Index : Type u} [CommRing R] [Fintype Index] [DecidableEq Index]

/-! ## Actual local groups over component bases -/

/-- The local closure-group carrier on the source component bases.  Unlike the
legacy descent interface, its `i`th group is genuinely over `R/Iᵢ`; no global
`R`-Hopf structure is inferred by restriction of scalars. -/
structure ComponentBaseAffineGroupData (I : ComponentIdealFamily R Index) where
  -- Lean 4.31: name the coordinate universe, no longer inferred for fields.
  localAffineGroup : ∀ i, AffineGroupHopf.{_, uLAG} (componentBase I.ideal i)

namespace ComponentBaseAffineGroupData

variable {I : ComponentIdealFamily R Index}

/-- The left local group after canonical base change to the pairwise base. -/
noncomputable def leftOverlapBaseChange
    (L : ComponentBaseAffineGroupData I) (i j : Index) :
    AffineGroupHopf (overlapBase I.ideal i j) := by
  letI := (QuotientBaseGeometry.componentToOverlapLeft I.ideal i j).toRingHom.toAlgebra
  exact (L.localAffineGroup i).baseChange (overlapBase I.ideal i j)

/-- The right local group after canonical base change to the pairwise base. -/
noncomputable def rightOverlapBaseChange
    (L : ComponentBaseAffineGroupData I) (i j : Index) :
    AffineGroupHopf (overlapBase I.ideal i j) := by
  letI := (QuotientBaseGeometry.componentToOverlapRight I.ideal i j).toRingHom.toAlgebra
  exact (L.localAffineGroup j).baseChange (overlapBase I.ideal i j)

end ComponentBaseAffineGroupData

/-- The quotient-base affine diagram indexed by the actual source family
`I`.  The family carries Vasiu's codimension-zero-prime and zero-intersection
conditions; the diagram itself uses only the canonical quotient maps derived
from those ideals. -/
noncomputable def componentIdealFamilyFiniteAffineAmalgamDiagram
    (I : ComponentIdealFamily R Index) : FiniteAffineAmalgamDiagram where
  R := R
  commRingR := inferInstance
  Index := Index
  indexFintype := inferInstance
  indexDecidableEq := inferInstance
  Local := componentBase I.ideal
  localCommRing := fun _ => inferInstance
  localAlgebra := fun _ => inferInstance
  Overlap := overlapBase I.ideal
  overlapCommRing := fun _ _ => inferInstance
  overlapAlgebra := fun _ _ => inferInstance
  restrictLeft := fun i j =>
    QuotientBaseGeometry.componentToOverlapLeft I.ideal i j
  restrictRight := fun i j =>
    QuotientBaseGeometry.componentToOverlapRight I.ideal i j
  overlapSymm := fun i j => QuotientBaseGeometry.overlapBaseComm I.ideal i j
  overlapSymm_left := by
    intro i j a
    exact congrArg (fun f => f a)
      (QuotientBaseGeometry.overlapBaseComm_comp_componentToOverlapLeft I.ideal i j)
  overlapSymm_right := by
    intro i j a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  TripleOverlap := tripleOverlapBase I.ideal
  tripleCommRing := fun _ _ _ => inferInstance
  tripleAlgebra := fun _ _ _ => inferInstance
  overlapToTripleLeft := fun i j k =>
    QuotientBaseGeometry.overlapToTripleLeft I.ideal i j k
  overlapToTripleRight := fun i j k =>
    QuotientBaseGeometry.overlapToTripleMiddle I.ideal i j k
  cocycle := by
    intro i j k a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl

/-- The finite affine algebra diagram on Vasiu's component and overlap bases. -/
noncomputable def sourceBaseFiniteAffineAmalgamDiagram : FiniteAffineAmalgamDiagram where
  R := D.R
  commRingR := D.commRingR
  Index := D.Index
  indexFintype := D.indexFintype
  indexDecidableEq := D.indexDecidableEq
  Local := D.ComponentBase
  localCommRing := fun _ => inferInstance
  localAlgebra := fun i => inferInstance
  Overlap := D.OverlapBase
  overlapCommRing := fun _ _ => inferInstance
  overlapAlgebra := fun _ _ => inferInstance
  restrictLeft := fun i j => D.componentToOverlapLeft i j
  restrictRight := fun i j => D.componentToOverlapRight i j
  overlapSymm := fun i j => D.overlapBaseComm i j
  overlapSymm_left := by
    intro i j a
    exact congrArg (fun f => f a)
      (overlapBaseComm_comp_componentToOverlapLeft D.quotientIdeal i j)
  overlapSymm_right := by
    intro i j a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  TripleOverlap := D.TripleOverlapBase
  tripleCommRing := fun _ _ _ => inferInstance
  tripleAlgebra := fun _ _ _ => inferInstance
  overlapToTripleLeft := fun i j k =>
    QuotientBaseGeometry.overlapToTripleLeft D.quotientIdeal i j k
  overlapToTripleRight := fun i j k =>
    QuotientBaseGeometry.overlapToTripleMiddle D.quotientIdeal i j k
  cocycle := by
    intro i j k a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl

theorem sourceBaseDiagram_local_base (i : D.Index) :
    (D.sourceBaseFiniteAffineAmalgamDiagram).Local i = D.ComponentBase i :=
  rfl

theorem sourceBaseDiagram_overlap_base (i j : D.Index) :
    (D.sourceBaseFiniteAffineAmalgamDiagram).Overlap i j = D.OverlapBase i j :=
  rfl

end VasiuAE3ActualSourceData

end VasiuICM
