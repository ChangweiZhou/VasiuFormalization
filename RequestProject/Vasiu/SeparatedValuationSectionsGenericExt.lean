import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import RequestProject.Crystalline.IntrinsicDrinfeldBasis

/-! Native valuative uniqueness makes integral sections of a separated
family equal from their exact generic restrictions. This forces coherence
of independently constructed finite-level integral markings. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R)) [IsSeparated p]

theorem separatedValuationSections_eq_of_generic
    (s t : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ p = 𝟙 _) (ht : t ≫ p = 𝟙 _)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ t) : s=t := by
  let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let V : ValuativeCommSq p := {
    R := R
    K := K
    i₁ := η ≫ s
    i₂ := 𝟙 _
    commSq := ⟨by simp only [Category.assoc,hs]; rfl⟩
  }
  let L : V.commSq.LiftStruct := { l := s, fac_left := rfl, fac_right := hs }
  let M : V.commSq.LiftStruct := { l := t, fac_left := h.symm, fac_right := ht }
  letI : Subsingleton V.commSq.LiftStruct := IsSeparated.valuativeCriterion p V
  exact congrArg (fun z : V.commSq.LiftStruct => z.l) (Subsingleton.elim L M)

theorem schemeHomOver_eq_of_valuation_generic
    (s t : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) p)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s.val =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ t.val) : s=t := by
  apply Subtype.ext
  exact separatedValuationSections_eq_of_generic R K p s.val t.val s.property t.property h

end VasiuICM
#print axioms VasiuICM.separatedValuationSections_eq_of_generic
#print axioms VasiuICM.schemeHomOver_eq_of_valuation_generic
