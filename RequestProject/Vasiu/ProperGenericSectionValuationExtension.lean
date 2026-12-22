import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! A generic section of an actual proper scheme over a valuation ring
extends uniquely over that SAME base. In particular the result applies to
finite torsion schemes of a produced good DVR model. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]

theorem properGenericSection_existsUnique_extension
    (x : Spec (CommRingCat.of K) ⟶ X)
    (hx : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃! s : Spec (CommRingCat.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = x ∧ s ≫ p = 𝟙 _ := by
  let V : ValuativeCommSq p := {
    R := R
    K := K
    i₁ := x
    i₂ := 𝟙 _
    commSq := ⟨by simpa only [Category.comp_id] using! hx⟩
  }
  have hv : ValuativeCriterion p := by
    have hp : IsProper p := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    change ((ValuativeCriterion p ∧ QuasiCompact p) ∧ QuasiSeparated p) ∧
      LocallyOfFiniteType p at hp
    exact hp.1.1.1
  obtain ⟨hu⟩ := hv V
  letI : Unique V.commSq.LiftStruct := hu
  refine ⟨(default : V.commSq.LiftStruct).l,
    ⟨(default : V.commSq.LiftStruct).fac_left,
      (default : V.commSq.LiftStruct).fac_right⟩, ?_⟩
  intro s hs
  let L : V.commSq.LiftStruct := { l := s, fac_left := hs.1, fac_right := hs.2 }
  exact congrArg (fun z : V.commSq.LiftStruct => z.l)
    (Subsingleton.elim L default)

end VasiuICM
#print axioms VasiuICM.properGenericSection_existsUnique_extension
