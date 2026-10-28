import RequestProject.Vasiu.IdealPowerGeometricThickening

/-! Compatible idempotents on the actual finite ideal-power thickenings.
This is finite infinitesimal data, not effectivity over a completion or an
étale neighbourhood. In particular no full section-map surjectivity is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {A : Type u} [CommRing A] (I : Ideal A)
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of A))

theorem idealPowerFamily_idempotent_unique_lift (n : ℕ)
    (e : Γ(idealPowerFamily I p 0,⊤)) (he : IsIdempotentElem e) :
    ∃! z : Γ(idealPowerFamily I p n,⊤), IsIdempotentElem z ∧
      (idealPowerFamilyInclusion I p (Nat.zero_le n)).appTop.hom z = e :=
  scheme_idempotent_unique_lift_closed_thickening
    (idealPowerFamilyInclusion I p (Nat.zero_le n)) e he

/-- Every actual quotient-base-change idempotent has a compatible family of unique
lifts through all finite ideal-power thickenings of the SAME original p. -/
theorem idealPowerFamily_exists_compatible_idempotents
    (e : Γ(idealPowerFamily I p 0,⊤)) (he : IsIdempotentElem e) :
    ∃ z : ∀ n : ℕ, Γ(idealPowerFamily I p n,⊤),
      (∀ n, IsIdempotentElem (z n)) ∧
      (∀ n, (idealPowerFamilyInclusion I p (Nat.zero_le n)).appTop.hom (z n) = e) ∧
      (∀ (m n : ℕ) (h : m ≤ n),
        (idealPowerFamilyInclusion I p h).appTop.hom (z n) = z m) ∧
      (∀ n (w : Γ(idealPowerFamily I p n,⊤)), IsIdempotentElem w →
        (idealPowerFamilyInclusion I p (Nat.zero_le n)).appTop.hom w = e → w = z n) := by
  have hex := fun n => idealPowerFamily_idempotent_unique_lift I p n e he
  choose z hz hu using hex
  refine ⟨z,fun n => (hz n).1,fun n => (hz n).2,?_,?_⟩
  · intro m n h
    apply hu m
    refine ⟨(hz n).1.map (idealPowerFamilyInclusion I p h).appTop.hom,?_⟩
    calc
      (idealPowerFamilyInclusion I p (Nat.zero_le m)).appTop.hom
          ((idealPowerFamilyInclusion I p h).appTop.hom (z n)) =
          (idealPowerFamilyInclusion I p (Nat.zero_le m) ≫
            idealPowerFamilyInclusion I p h).appTop.hom (z n) := by
              rw [Scheme.Hom.comp_appTop]
              rfl
      _ = (idealPowerFamilyInclusion I p (Nat.zero_le n)).appTop.hom (z n) := by
        rw [idealPowerFamilyInclusion_comp]
      _ = e := (hz n).2
  · intro n w hw hwe
    exact hu n w ⟨hw,hwe⟩

end VasiuICM
#print axioms VasiuICM.idealPowerFamily_exists_compatible_idempotents
