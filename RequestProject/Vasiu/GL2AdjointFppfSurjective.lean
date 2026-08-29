import RequestProject.Vasiu.GL2AdjointFppfChartV

/-!
# The standard represented quotient `GL₂ → PGL₂` is fppf-surjective

The two explicit Laurent charts cover the represented adjoint quotient.  Their
faithful-flatness proofs descend along the finite principal cover, and the
result combines with finite presentation to construct the theorem required by
the modular Hodge-cover data.
-/

namespace VasiuICM
namespace GL2Adjoint

open scoped TensorProduct

local notation "A" => pgl2.Coord
local notation "B" => gl2.Coord

noncomputable local instance adjointQuotientDescentAlgebra : Algebra A B :=
  adjointQuotientAlgHom.toRingHom.toAlgebra

local instance adjointQuotientDescentScalarTower : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq fun r =>
    (adjointQuotientAlgHom.commutes r).symm

theorem chartU_chartV_span_eq_top :
    Ideal.span ({chartU, chartV} : Set A) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  rw [← chartU_sub_chartV]
  exact Ideal.sub_mem _
    (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp))

theorem adjointQuotient_faithfullyFlat :
    adjointQuotient.coordRingHom.FaithfullyFlat := by
  change Module.FaithfullyFlat A B
  let f : Fin 2 → A := ![chartU, chartV]
  have hf : Ideal.span (Set.range f) = ⊤ := by
    rw [show Set.range f = ({chartU, chartV} : Set A) by
      simp [f, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]]
    exact chartU_chartV_span_eq_top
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
    · change Module.FaithfullyFlat (Localization.Away chartU)
        (Localization.Away chartU ⊗[A] B)
      exact chartU_baseChange_faithfullyFlat
    · change Module.FaithfullyFlat (Localization.Away chartV)
        (Localization.Away chartV ⊗[A] B)
      exact chartV_baseChange_faithfullyFlat

theorem adjointQuotient_isFppfSurjective :
    adjointQuotient.IsFppfSurjective := by
  exact ⟨adjointQuotient_faithfullyFlat,
    adjointQuotient_finitePresentation⟩

noncomputable def standardAdjointQuotientFppfTheorem :
    StandardAdjointQuotientFppfTheorem where
  apply_theorem := adjointQuotient_isFppfSurjective

end GL2Adjoint
end VasiuICM
