import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# A finite étale map restricted to closed open pieces

If `t : X → Y` is finite étale, `A ⊆ X` is closed open and `B ⊆ Y` is open with `t(A) ⊆ B`, then
the restriction `A → B` is finite étale. Used for the transitions of the induced finite-level models
in Va3 Lemma 6.2.3 (they are restrictions of the transitions of the model of `(G₂,X₂)`).
-/

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory

universe u

theorem restrict_finite_etale {X Y : Scheme.{u}} (t : X ⟶ Y) [IsFinite t] [Etale t]
    (A : X.Opens) (hA : IsClosed (A : Set X)) (B : Y.Opens) (τ : (A : Scheme) ⟶ (B : Scheme))
    (hτ : τ ≫ B.ι = A.ι ≫ t) : IsFinite τ ∧ Etale τ := by
  have hsub : Set.range A.ι ⊆ Set.range (t ⁻¹ᵁ B).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show t (A.ι z) ∈ (B : Set Y)
    rw [← Scheme.Hom.comp_apply, ← hτ, Scheme.Hom.comp_apply]
    rw [← Scheme.Opens.range_ι]; exact ⟨_, rfl⟩
  let j : (A : Scheme) ⟶ (t ⁻¹ᵁ B : Scheme) := IsOpenImmersion.lift _ A.ι hsub
  have hj : j ≫ (t ⁻¹ᵁ B).ι = A.ι := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (j ≫ (t ⁻¹ᵁ B).ι) := by rw [hj]; infer_instance
  have hjo : IsOpenImmersion j := IsOpenImmersion.of_comp j (t ⁻¹ᵁ B).ι
  have hjc : IsClosedImmersion j := by
    refine IsClosedImmersion.of_isPreimmersion _ ?_
    have : Set.range j = (t ⁻¹ᵁ B).ι ⁻¹' (A : Set X) := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        show (t ⁻¹ᵁ B).ι (j a) ∈ (A : Set X)
        rw [← Scheme.Hom.comp_apply, hj, ← Scheme.Opens.range_ι]; exact ⟨a, rfl⟩
      · intro hz
        rw [← Scheme.Opens.range_ι] at hz
        obtain ⟨a, ha⟩ := hz
        refine ⟨a, (t ⁻¹ᵁ B).ι.isOpenEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply, hj, ha]
    rw [this]
    exact hA.preimage (t ⁻¹ᵁ B).ι.continuous
  have hτ' : τ = j ≫ t ∣_ B := by
    rw [← cancel_mono B.ι, hτ, Category.assoc, morphismRestrict_ι, ← Category.assoc, hj]
  rw [hτ']
  exact ⟨inferInstance, inferInstance⟩

end VasiuICM.FiniteLevel
