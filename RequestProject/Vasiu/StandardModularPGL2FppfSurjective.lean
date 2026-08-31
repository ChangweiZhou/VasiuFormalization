import RequestProject.Vasiu.StandardModularPGL2FppfChartV
import RequestProject.Verified.FlatCoverDescent

/-!
# The integral modular adjoint quotient is fppf-surjective

The two explicit Laurent charts cover the represented integral adjoint
quotient.  Faithful flatness on their arbitrary base changes therefore
descends along this finite principal cover.  Together with the existing
finite-presentation theorem, this proves the actual fppf-surjectivity of
`GL₂ → PGL₂` over `Z_(p)`.
-/

namespace VasiuICM
namespace GL2AdjointIntegralModel

open GL2AdjointBase
open scoped TensorProduct

variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp
local notation "A" => IntegralAdjointCoord p hp
local notation "B" => GeneralLinearCoordinate.Coordinate (Fin 2) O

noncomputable local instance integralAdjointQuotientDescentAlgebra :
    Algebra A B :=
  (integralAdjointQuotientAlgHom p hp).toRingHom.toAlgebra

local instance integralAdjointQuotientDescentScalarTower :
    IsScalarTower O A B :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((integralAdjointQuotientAlgHom p hp).commutes r).symm

/-- Faithful flatness of the coordinate map of the actual integral adjoint
quotient, obtained by descent from its two explicit principal Laurent
charts. -/
theorem integralAdjointQuotient_faithfullyFlat
    (five_le_p : 5 ≤ p) :
    (integralAdjointQuotient p hp).coordRingHom.FaithfullyFlat := by
  change Module.FaithfullyFlat A B
  let f : Fin 2 → A :=
    ![integralChartU p hp five_le_p, integralChartV p hp five_le_p]
  have hf : Ideal.span (Set.range f) = ⊤ := by
    rw [show Set.range f =
        ({integralChartU p hp five_le_p,
          integralChartV p hp five_le_p} : Set A) by
      simp [f, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]]
    exact integralChartU_integralChartV_span_eq_top p hp five_le_p
  apply Module.FaithfullyFlat.of_faithfullyFlat_cover
    (S := fun i : Fin 2 => Localization.Away (f i))
    (M := B)
  · intro m hm
    have hmiss : ∃ i, f i ∉ m := by
      by_contra hcon
      push_neg at hcon
      exact hm.ne_top (top_le_iff.mp (hf ▸ Ideal.span_le.mpr (by
        rintro x ⟨i, rfl⟩
        exact hcon i)))
    obtain ⟨i, hi⟩ := hmiss
    exact ⟨i, Module.map_localizationAway_ne_top hm.isPrime hi⟩
  · intro i
    fin_cases i
    · change Module.FaithfullyFlat
        (Localization.Away (integralChartU p hp five_le_p))
        (Localization.Away (integralChartU p hp five_le_p) ⊗[A] B)
      exact integralChartU_baseChange_faithfullyFlat p hp five_le_p
    · change Module.FaithfullyFlat
        (Localization.Away (integralChartV p hp five_le_p))
        (Localization.Away (integralChartV p hp five_le_p) ⊗[A] B)
      exact integralChartV_baseChange_faithfullyFlat p hp five_le_p

/-- The actual represented integral quotient `GL₂ → PGL₂` is an fppf
epimorphism. -/
theorem integralAdjointQuotient_isFppfSurjective
    (five_le_p : 5 ≤ p) :
    (integralAdjointQuotient p hp).IsFppfSurjective := by
  exact ⟨integralAdjointQuotient_faithfullyFlat p hp five_le_p,
    integralAdjointQuotient_finitePresentation p hp⟩

end GL2AdjointIntegralModel
end VasiuICM
