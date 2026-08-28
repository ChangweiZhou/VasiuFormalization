import RequestProject.Vasiu.GL2AdjointIntegralRepresentation

/-!
# Compact integral levels in the represented adjoint group

For a compact integral ring embedding `O → A`, the represented adjoint group
is a closed subgroup of `GL₃`.  This module defines its integral subgroup as
the preimage of the integral `GL₃(A)` subgroup.  Closed-embedding topology and
the generic inverse-pair theorem make this subgroup compact; coordinate
continuity makes it open when the image of `O` is open in `A`.

The adjoint representation preserves integral matrix and inverse-matrix
entries, so the integral `GL₂(A)` subgroup maps into this adjoint level.
-/

namespace VasiuICM
namespace GL2AdjointIntegralLevel

universe u

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra ℚ A]

set_option linter.unusedSectionVars false

noncomputable local instance gl3Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 3) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

/-- The adjoint integral subgroup cut out by the closed immersion into
`GL₃`: its image matrix and inverse matrix have entries in `O`. -/
noncomputable def adjointIntegralSubgroup (ι : O →+* A) :
    Subgroup (GL2Adjoint.pgl2.Points A) :=
  Subgroup.comap
    (AffineGroupHopf.Hom.pointsMap
      (A := A) GL2Adjoint.adjointImageInclusion)
    (GeneralLinearIntegralCompactness.pointIntegralSubgroup
      (n := Fin 3) ι)

theorem adjointImageInclusion_isClosedImmersion :
    GL2Adjoint.adjointImageInclusion.IsClosedImmersion := by
  change Function.Surjective
    (Ideal.Quotient.mkₐ ℚ GL2Adjoint.adjointKernel.toIdeal)
  exact Ideal.Quotient.mk_surjective

/-- Integral `GL₂` points map into the integral adjoint subgroup. -/
theorem coverIntegralSubgroup_mapsTo_adjoint
    (ι : O →+* A) :
    (GeneralLinearIntegralCompactness.pointIntegralSubgroup
      (n := Fin 2) ι).map
        (AffineGroupHopf.Hom.pointsMap
          (A := A) GL2Adjoint.adjointQuotient) ≤
      adjointIntegralSubgroup ι := by
  rintro y ⟨g, hg, rfl⟩
  change AffineGroupHopf.Hom.pointsMap
      (A := A) GL2Adjoint.adjointImageInclusion
      (AffineGroupHopf.Hom.pointsMap
        (A := A) GL2Adjoint.adjointQuotient g) ∈
    GeneralLinearIntegralCompactness.pointIntegralSubgroup
      (n := Fin 3) ι
  change GeneralLinearIntegralCompactness.matrixIntegral ι
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) ℚ
      (AffineGroupHopf.Hom.pointsMap
        (A := A) GL2Adjoint.adjointImageInclusion
        (AffineGroupHopf.Hom.pointsMap
          (A := A) GL2Adjoint.adjointQuotient g)))
  change GeneralLinearIntegralCompactness.matrixIntegral ι
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) at hg
  have hrep := GL2AdjointIntegral.representation_matrixIntegral ι
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) hg
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    GL2Adjoint.adjoint_factorization]
  rw [GL2Adjoint.pointsMap_adjointBialgHom_matrix]
  exact hrep

section Topology

variable [TopologicalSpace O] [IsTopologicalRing O]
  [CompactSpace O] [T2Space O]
variable [TopologicalSpace A] [IsTopologicalRing A] [T1Space A]

theorem adjointIntegralSubgroup_isCompact
    (ι : O →+* A) (hιinj : Function.Injective ι)
    (hιcont : Continuous ι) :
    @IsCompact (GL2Adjoint.pgl2.Points A)
      (AffineGroupHopf.Points.evaluationTopology GL2Adjoint.pgl2 A)
      (adjointIntegralSubgroup ι : Set (GL2Adjoint.pgl2.Points A)) := by
  letI : TopologicalSpace (GL2Adjoint.pgl2.Points A) :=
    AffineGroupHopf.Points.evaluationTopology GL2Adjoint.pgl2 A
  letI : TopologicalSpace (GL2Adjoint.gl3.Points A) :=
    AffineGroupHopf.Points.evaluationTopology GL2Adjoint.gl3 A
  change IsCompact
    ((AffineGroupHopf.Hom.pointsMap
      (A := A) GL2Adjoint.adjointImageInclusion) ⁻¹'
      (GeneralLinearIntegralCompactness.pointIntegralSubgroup
        (n := Fin 3) ι : Set (GL2Adjoint.gl3.Points A)))
  exact
    (AffineGroupHopf.Hom.IsClosedImmersion.pointsMap_isClosedEmbedding_evaluationTopology
      adjointImageInclusion_isClosedImmersion).isCompact_preimage
      (GeneralLinearIntegralCompactness.pointIntegralSubgroup_isCompact
        (n := Fin 3) ι hιinj hιcont)

theorem adjointIntegralSubgroup_isOpen
    (ι : O →+* A) (hopen : IsOpen (Set.range ι)) :
    @IsOpen (GL2Adjoint.pgl2.Points A)
      (AffineGroupHopf.Points.evaluationTopology GL2Adjoint.pgl2 A)
      (adjointIntegralSubgroup ι : Set (GL2Adjoint.pgl2.Points A)) := by
  letI : TopologicalSpace (GL2Adjoint.pgl2.Points A) :=
    AffineGroupHopf.Points.evaluationTopology GL2Adjoint.pgl2 A
  letI : TopologicalSpace (GL2Adjoint.gl3.Points A) :=
    AffineGroupHopf.Points.evaluationTopology GL2Adjoint.gl3 A
  exact
    (GeneralLinearIntegralCompactness.pointIntegralSubgroup_isOpen
      (n := Fin 3) ι hopen).preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        GL2Adjoint.adjointImageInclusion)

theorem adjointIntegralSubgroup_isCompactOpen
    (ι : O →+* A) (hιinj : Function.Injective ι)
    (hιcont : Continuous ι) (hopen : IsOpen (Set.range ι)) :
    @IsCompact (GL2Adjoint.pgl2.Points A)
        (AffineGroupHopf.Points.evaluationTopology GL2Adjoint.pgl2 A)
        (adjointIntegralSubgroup ι : Set (GL2Adjoint.pgl2.Points A)) ∧
      @IsOpen (GL2Adjoint.pgl2.Points A)
        (AffineGroupHopf.Points.evaluationTopology GL2Adjoint.pgl2 A)
        (adjointIntegralSubgroup ι : Set (GL2Adjoint.pgl2.Points A)) :=
  ⟨adjointIntegralSubgroup_isCompact ι hιinj hιcont,
    adjointIntegralSubgroup_isOpen ι hopen⟩

end Topology
end GL2AdjointIntegralLevel
end VasiuICM
