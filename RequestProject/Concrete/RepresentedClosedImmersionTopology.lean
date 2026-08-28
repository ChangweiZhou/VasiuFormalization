import RequestProject.Concrete.AdelicLevel
import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# Evaluation topology for represented closed immersions

A closed immersion of represented affine groups has a surjective coordinate
map.  Surjectivity shows that every source-coordinate evaluation factors
through a target-coordinate evaluation, so the induced map on points carries
the subspace topology.  Its range is the common zero locus of the coordinate
kernel.  Over a `T₁` topological coefficient ring this makes the point map a
closed embedding.
-/

namespace VasiuICM
namespace AffineGroupHopf

universe u v w

open Topology

theorem isInducing_pi_precomp_of_surjective
    {ι ι' X : Type*} [TopologicalSpace X]
    (f : ι' → ι) (hf : Function.Surjective f) :
    IsInducing (fun g : ι → X => g ∘ f) := by
  constructor
  rw [Pi.induced_precomp, Pi.topologicalSpace]
  apply le_antisymm
  · exact le_iInf fun j => iInf_le_of_le (f j) le_rfl
  · exact le_iInf fun i => by
      obtain ⟨j, rfl⟩ := hf i
      exact iInf_le_of_le j le_rfl

namespace Hom

variable {k : Type u} [CommRing k]
variable {G H : AffineGroupHopf.{u, v} k}
variable {A : Type w} [CommRing A] [Algebra k A]

/-- A closed immersion induces the subspace topology on represented points
equipped with coordinate-evaluation topologies. -/
theorem IsClosedImmersion.pointsMap_isInducing_evaluationTopology
    [TopologicalSpace A] {f : AffineGroupHopf.Hom G H}
    (hf : f.IsClosedImmersion) :
    @IsInducing (G.Points A) (H.Points A)
      (Points.evaluationTopology G A) (Points.evaluationTopology H A)
      (pointsMap (A := A) f) := by
  letI : TopologicalSpace (G.Points A) := Points.evaluationTopology G A
  letI : TopologicalSpace (H.Points A) := Points.evaluationTopology H A
  let sourceCoordinates : G.Points A → (G.Coord → A) :=
    fun g x => g x
  let targetCoordinates : H.Points A → (H.Coord → A) :=
    fun h x => h x
  have hsource : IsInducing sourceCoordinates := ⟨rfl⟩
  have htarget : IsInducing targetCoordinates := ⟨rfl⟩
  have hprecomp : IsInducing
      (fun g : G.Coord → A => g ∘ (f : H.Coord → G.Coord)) :=
    isInducing_pi_precomp_of_surjective (f : H.Coord → G.Coord) hf
  have hcomp : IsInducing
      ((fun g : G.Coord → A => g ∘ (f : H.Coord → G.Coord)) ∘
        sourceCoordinates) :=
    hprecomp.comp hsource
  have heq :
      targetCoordinates ∘ pointsMap (A := A) f =
        (fun g : G.Coord → A => g ∘ (f : H.Coord → G.Coord)) ∘
          sourceCoordinates := by
    funext g x
    rfl
  rw [← heq] at hcomp
  exact htarget.of_comp_iff.mp hcomp

/-- The range of a closed immersion on points consists exactly of the points
whose coordinate homomorphisms kill the coordinate-map kernel. -/
theorem IsClosedImmersion.pointsMap_range_eq
    {f : AffineGroupHopf.Hom G H} (hf : f.IsClosedImmersion) :
    Set.range (pointsMap (A := A) f) =
      {h : H.Points A |
        RingHom.ker f.coordRingHom ≤
          RingHom.ker (Points.toAlgHom h).toRingHom} := by
  ext h
  constructor
  · rintro ⟨g, rfl⟩ x hx
    change f x = 0 at hx
    change (Points.toAlgHom g) (f x) = 0
    rw [show f x = 0 from hx, map_zero]
  · intro hh
    let gAlg : G.Coord →ₐ[k] A :=
      AlgHom.liftOfSurjective f.coordAlgHom hf
        (Points.toAlgHom h) hh
    let g : G.Points A := Points.ofAlgHom gAlg
    refine ⟨g, ?_⟩
    apply Points.ext
    intro x
    exact AlgHom.liftOfSurjective_apply f.coordAlgHom hf
      (Points.toAlgHom h) hh x

/-- Over a `T₁` coefficient ring, the point range of a closed immersion is
closed for coordinate-evaluation topologies. -/
theorem IsClosedImmersion.pointsMap_range_isClosed_evaluationTopology
    [TopologicalSpace A] [T1Space A] {f : AffineGroupHopf.Hom G H}
    (hf : f.IsClosedImmersion) :
    @IsClosed (H.Points A) (Points.evaluationTopology H A)
      (Set.range (pointsMap (A := A) f)) := by
  letI : TopologicalSpace (H.Points A) := Points.evaluationTopology H A
  rw [hf.pointsMap_range_eq]
  rw [show
      {h : H.Points A |
        RingHom.ker f.coordRingHom ≤
          RingHom.ker (Points.toAlgHom h).toRingHom} =
        ⋂ x : H.Coord, ⋂ (_ : f x = 0), {h : H.Points A | h x = 0} by
      ext h
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hh x hx
        exact hh hx
      · intro hh x hx
        exact hh x hx]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_singleton.preimage
      (Points.evaluation_continuous H A x)

/-- A closed immersion of represented affine groups is a closed embedding on
points for coordinate-evaluation topologies over a `T₁` coefficient ring. -/
theorem IsClosedImmersion.pointsMap_isClosedEmbedding_evaluationTopology
    [TopologicalSpace A] [T1Space A] {f : AffineGroupHopf.Hom G H}
    (hf : f.IsClosedImmersion) :
    @IsClosedEmbedding (G.Points A) (H.Points A)
      (Points.evaluationTopology G A) (Points.evaluationTopology H A)
      (pointsMap (A := A) f) := by
  letI : TopologicalSpace (G.Points A) := Points.evaluationTopology G A
  letI : TopologicalSpace (H.Points A) := Points.evaluationTopology H A
  exact
    { toIsEmbedding :=
        ⟨hf.pointsMap_isInducing_evaluationTopology,
          hf.pointsMap_injective A⟩
      isClosed_range := hf.pointsMap_range_isClosed_evaluationTopology }

end Hom
end AffineGroupHopf
end VasiuICM
