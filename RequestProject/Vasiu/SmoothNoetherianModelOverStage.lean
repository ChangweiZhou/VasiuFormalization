import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Adjoin.FG

/-! A genuine smooth model over an enlargement of a prescribed noetherian
coefficient stage. This does not identify a previously chosen model or descend
transition maps. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM

theorem exists_smooth_noetherian_model_over_stage
    (C : Type w) [CommRing C] [IsNoetherianRing C]
    (R : Type u) [CommRing R] [Algebra C R]
    (B : Type v) [CommRing B] [Algebra R B] [Algebra.Smooth R B] :
    ∃ (D : Subalgebra C R) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra D B₀),
      D.FG ∧ IsNoetherianRing D ∧ Algebra.Smooth D B₀ ∧
      Nonempty (R ⊗[D] B₀ ≃ₐ[R] B) := by
  obtain ⟨D, B₀, hB₀, hDB₀, hfg, hsm, ⟨e⟩⟩ :=
    Algebra.Smooth.exists_subalgebra_fg C R B
  exact ⟨D, B₀, hB₀, hDB₀, hfg, isNoetherianRing_of_fg hfg, hsm, ⟨e.symm⟩⟩

end VasiuICM
#print axioms VasiuICM.exists_smooth_noetherian_model_over_stage
