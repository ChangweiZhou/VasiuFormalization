import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField

/-! # Field-valued points detect sections on a reduced scheme

The basic-open criterion in Mathlib identifies vanishing in every residue
field with an empty basic open. Reducedness then forces the section itself
to vanish. For global sections, pullback along every field-valued point
suffices, by applying this criterion to the canonical residue-field points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace VasiuICM

/-- On a reduced scheme, a section vanishing in every residue field is zero. -/
theorem reducedScheme_section_eq_zero_of_residueEvaluations
    (X : Scheme.{u}) [AlgebraicGeometry.IsReduced X] (U : X.Opens) (s : Γ(X, U))
    (h : ∀ x : U, X.evaluation U x x.property s = 0) : s = 0 := by
  apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot s
  exact (X.basicOpen_eq_bot_iff_forall_evaluation_eq_zero s).mpr h

/-- A global section of a reduced scheme is zero if every field-valued
point pulls it back to zero. It is enough to test fields in the universe
of the scheme, since the residue fields belong to that universe. -/
theorem reducedScheme_globalSection_eq_zero_of_fieldPoint_pullbacks
    (X : Scheme.{u}) [AlgebraicGeometry.IsReduced X] (s : Γ(X, ⊤))
    (h : ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ X), p.appTop s = 0) :
    s = 0 := by
  apply reducedScheme_section_eq_zero_of_residueEvaluations X ⊤ s
  intro x
  let p : Spec (X.residueField x.1) ⟶ X := X.fromSpecResidueField x.1
  let y : Spec (X.residueField x.1) := IsLocalRing.closedPoint (X.residueField x.1)
  have hp : p.appTop s = 0 := h (X.residueField x.1) p
  have hn := Scheme.Γevaluation_naturality_apply p y s
  have hz : X.Γevaluation (p y) s = 0 := by
    apply (p.residueFieldMap y).hom.injective
    rw [map_zero, hn, hp, map_zero]
  have hpy : p y = x.1 := X.fromSpecResidueField_apply x.1 y
  change X.Γevaluation x.1 s = 0
  exact (congrArg (fun z : X => X.Γevaluation z s = 0) hpy).mp hz

/-- Equality of global sections on a reduced scheme can be checked after
pullback to every field-valued point. -/
theorem reducedScheme_globalSections_ext_fieldPoints
    (X : Scheme.{u}) [AlgebraicGeometry.IsReduced X] (s t : Γ(X, ⊤))
    (h : ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ X),
      p.appTop s = p.appTop t) : s = t := by
  apply sub_eq_zero.mp
  apply reducedScheme_globalSection_eq_zero_of_fieldPoint_pullbacks X (s - t)
  intro K _ p
  rw [map_sub, h K p, sub_self]

end VasiuICM

#print axioms VasiuICM.reducedScheme_section_eq_zero_of_residueEvaluations
#print axioms VasiuICM.reducedScheme_globalSection_eq_zero_of_fieldPoint_pullbacks
#print axioms VasiuICM.reducedScheme_globalSections_ext_fieldPoints
