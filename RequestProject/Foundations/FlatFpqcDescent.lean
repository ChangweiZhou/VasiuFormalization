import Mathlib.AlgebraicGeometry.Morphisms.Descent
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Flatness descends along fpqc covers

This is the flatness step in the descent of the all-level component in
Va3, Lemma 6.2.3. It uses faithfully flat descent of modules and imposes no
finite-presentation or smoothness hypothesis on the descended morphism.
-/

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.FlatBaseChange

/-- Ring-theoretic flatness codescends along faithfully flat maps. -/
theorem flat_codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Flat RingHom.FaithfullyFlat := by
  refine RingHom.CodescendsAlong.mk
    RingHom.FaithfullyFlat RingHom.Flat.propertyIsLocal.respectsIso ?_
  intro R S T _ _ _ _ _ hff hflat
  rw [RingHom.faithfullyFlat_algebraMap_iff] at hff
  rw [RingHom.flat_algebraMap_iff] at hflat ⊢
  exact Module.Flat.of_flat_tensorProduct R T S

/-- Flatness is local for the fpqc topology, without finite type. -/
instance flat_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong @Flat
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  apply HasRingHomProperty.descendsAlong
    (P := @Flat) (Q := RingHom.Flat)
    (P' := @Surjective ⊓ @Flat) (Q' := RingHom.FaithfullyFlat)
    (fun {_ _} (f : Scheme.Hom _ _) h ↦ by
      have hle := IsLocalIso.le_of_isZariskiLocalAtSource (@Flat)
      exact ⟨h.2, hle _ _ f h.1⟩)
    (fun {_ _} f h ↦
      (flat_and_surjective_SpecMap_iff f).mp ⟨h.2, h.1⟩)
    flat_codescendsAlong_faithfullyFlat

end VasiuICM.FlatBaseChange
