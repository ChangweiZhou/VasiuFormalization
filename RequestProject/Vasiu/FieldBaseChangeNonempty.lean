import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Every actual field-base change of a nonempty scheme over a field is
nonempty, by surjectivity of the field-spectrum map and its pullback. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem field_baseChange_nonempty
    {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} [Nonempty X]
    (p : X ⟶ Spec (.of k)) (t : Spec (.of K) ⟶ Spec (.of k)) :
    Nonempty ↥(pullback p t : Scheme.{u}) := by
  letI : Surjective t := ⟨Function.surjective_to_subsingleton t⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,hy⟩ := (pullback.fst p t).surjective x
  exact ⟨y⟩

end VasiuICM
#print axioms VasiuICM.field_baseChange_nonempty
