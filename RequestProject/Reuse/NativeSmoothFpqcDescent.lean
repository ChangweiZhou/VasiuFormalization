import RequestProject.Reuse.FaithfulFlatSmoothDescent
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Descent

/-! Native smoothness fpqc descent, using actual faithful-flat algebraic
smoothness descent and the pinned finite-presentation descent theorem. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

/-- No finite-presentation premise is added to native ring-map codescent:
it is first descended from the given smooth tensor base change. -/
theorem smooth_codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Smooth RingHom.FaithfullyFlat := by
  refine .mk _ (RingHom.Smooth.stableUnderComposition.respectsIso
    (fun e => RingHom.Smooth.of_bijective e.bijective)) fun D S B _ _ _ _ _ h h' => ?_
  rw [RingHom.smooth_algebraMap] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  letI := h
  letI := h'
  letI : Algebra.FinitePresentation D B :=
    Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat S
  exact smooth_of_faithful_tensorBaseChange D S B

/-- Exact Mathlib Smooth descends along actual surjective flat quasi-compact
morphisms. This is not a new predicate on schemes or a changed theorem boundary. -/
instance nativeSmooth_descendsAlong_fpqc :
    MorphismProperty.DescendsAlong (@Smooth) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  refine HasRingHomProperty.descendsAlong
    (P := @Smooth) (P' := @Surjective ⊓ @Flat)
    (Q := RingHom.Smooth) (Q' := RingHom.FaithfullyFlat)
    ?_ ?_ smooth_codescendsAlong_faithfullyFlat
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  · intro D S f hf
    exact (flat_and_surjective_SpecMap_iff f).mp ⟨hf.2,hf.1⟩

end VasiuICM
#print axioms VasiuICM.smooth_codescendsAlong_faithfullyFlat
#print axioms VasiuICM.nativeSmooth_descendsAlong_fpqc
