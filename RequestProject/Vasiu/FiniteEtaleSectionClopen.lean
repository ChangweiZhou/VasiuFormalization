import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.Clopen

/-! Actual finite étale sections have clopen ranges; their collision loci and
the image of any clopen omitted set are clopen. No flatness of a closed cut is
assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteEtaleSectionLocus
variable {X S : Scheme.{u}} (p : X ⟶ S) [IsFinite p] [Etale p]

theorem section_isOpenImmersion (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    IsOpenImmersion s := by
  letI : Mono s := mono_of_mono_fac hs
  letI : Etale (s ≫ p) := by rw [hs]; infer_instance
  letI : Etale s := Etale.of_comp s p
  exact IsOpenImmersion.of_flat_of_mono s

theorem section_isClosedImmersion (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    IsClosedImmersion s := by
  letI : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  exact IsClosedImmersion.of_comp (g := p) s

theorem section_range_isClopen (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    IsClopen (Set.range s) := by
  letI := section_isOpenImmersion p s hs
  letI := section_isClosedImmersion p s hs
  exact ⟨s.isClosedEmbedding.isClosed_range,s.isOpenEmbedding.isOpen_range⟩

theorem section_collision_isClopen (s t : S ⟶ X)
    (hs : s ≫ p = 𝟙 S) (ht : t ≫ p = 𝟙 S) :
    IsClopen {x : S | s x = t x} := by
  have he : {x : S | s x = t x} = s ⁻¹' Set.range t := by
    ext x
    constructor
    · intro hx
      exact ⟨x,hx.symm⟩
    · rintro ⟨y,hy⟩
      have hxy := congrArg p hy
      change (t ≫ p) y = (s ≫ p) x at hxy
      rw [ht,hs] at hxy
      change y=x at hxy
      subst y
      exact hy.symm
  rw [he]
  exact (section_range_isClopen p t ht).preimage s.continuous

theorem image_isClopen {V : Set X} (hV : IsClopen V) : IsClopen (p '' V) :=
  ⟨p.isClosedMap V hV.isClosed,p.isOpenMap V hV.isOpen⟩

end VasiuICM.FiniteEtaleSectionLocus
#print axioms VasiuICM.FiniteEtaleSectionLocus.section_range_isClopen
#print axioms VasiuICM.FiniteEtaleSectionLocus.section_collision_isClopen
#print axioms VasiuICM.FiniteEtaleSectionLocus.image_isClopen
