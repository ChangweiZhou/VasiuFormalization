import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! A section square is cartesian when its upper chart is mono and the
section retractions commute. Pure categorical receiver, no geometric premise
of cartesianness is assumed. -/
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {C : Type u} [Category.{v} C]

theorem splitSection_isPullback {D Q T P : C}
    (a : D ⟶ Q) (r : Q ⟶ D) (j : D ⟶ T) (k : Q ⟶ P)
    (e : T ⟶ P) (q : P ⟶ T) [Mono k]
    (ha : a ≫ r = 𝟙 D) (he : e ≫ q = 𝟙 T)
    (hr : r ≫ j = k ≫ q) (hs : a ≫ k = j ≫ e) :
    IsPullback a j k e := by
  refine ⟨⟨hs⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ r) ?_ ?_ ?_⟩⟩
  · intro s
    apply (cancel_mono k).mp
    calc
      ((s.fst ≫ r) ≫ a) ≫ k = s.fst ≫ (r ≫ j) ≫ e := by
        simp only [Category.assoc, hs]
      _ = (s.fst ≫ k) ≫ q ≫ e := by rw [hr]; simp only [Category.assoc]
      _ = s.snd ≫ e := by
        rw [s.condition]
        simp only [Category.assoc]
        rw [← Category.assoc e q e, he, Category.id_comp]
      _ = s.fst ≫ k := s.condition.symm
  · intro s
    rw [Category.assoc, hr, ← Category.assoc, s.condition]
    simp only [Category.assoc, he, Category.comp_id]
  · intro s m h₁ h₂
    have h := congrArg (fun z => z ≫ r) h₁
    simpa only [Category.assoc, ha, Category.comp_id] using! h
end VasiuICM
#print axioms VasiuICM.splitSection_isPullback
