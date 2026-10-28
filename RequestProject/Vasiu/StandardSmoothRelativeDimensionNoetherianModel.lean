import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Adjoin.FG

/-! Genuine relative-dimension-preserving smooth model construction; this is
stronger than ordinary smooth noetherian descent, with the dimension retained. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM

theorem exists_standardSmooth_relativeDimension_noetherian_model_over_stage
    (C : Type w) [CommRing C] [IsNoetherianRing C]
    (R : Type u) [CommRing R] [Algebra C R]
    (B : Type v) [CommRing B] [Algebra R B] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R B] :
    ∃ (D : Subalgebra C R) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra D B₀),
      D.FG ∧ IsNoetherianRing D ∧
      Algebra.IsStandardSmoothOfRelativeDimension n D B₀ ∧
      Nonempty (R ⊗[D] B₀ ≃ₐ[R] B) := by
  obtain ⟨D,B₀,hB₀,hDB₀,hfg,hsm,⟨e⟩⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_subalgebra_fg C R B n
  exact ⟨D,B₀,hB₀,hDB₀,hfg,isNoetherianRing_of_fg hfg,hsm,⟨e.symm⟩⟩

end VasiuICM
#print axioms VasiuICM.exists_standardSmooth_relativeDimension_noetherian_model_over_stage
