import RequestProject.Vasiu.SuppliedCompactificationEventuallyProper
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Conditional receiver for an actual immersion into a proper ambient scheme.
The compactifying open immersion is the native schematic-image factorization.
Neither an immersion nor a Chow modification is constructed here. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {Y P : Scheme.{u}}

theorem supplied_immersion_eventually_proper
    (r : Y ⟶ Spec (.of D)) (q : P ⟶ Spec (.of D))
    (j : Y ⟶ P) (hj : j ≫ q = r)
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r]
    [IsImmersion j] [IsProper q]
    [IsProper (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap D R))))]
    (E0 : Subalgebra D R) (hE0 : E0.FG) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsProper (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  letI : QuasiCompact (j ≫ q) := hj.symm ▸ inferInstance
  letI : QuasiCompact j := QuasiCompact.of_comp j q
  have hfactor : j.toImage ≫ (j.imageι ≫ q) = r := by
    rw [← Category.assoc, j.toImage_imageι, hj]
  exact supplied_compactification_eventually_proper r (j.imageι ≫ q)
    j.toImage hfactor E0 hE0

end VasiuICM
#print axioms VasiuICM.supplied_immersion_eventually_proper
