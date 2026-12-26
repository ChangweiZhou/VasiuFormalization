import RequestProject.Bridge.TauCetiAnalyticCMDescent
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Lifts

/-!
# The analytic CM endomorphisms are defined over a number field

If `g₂` and `g₃` of `L` are algebraic, then for every multiplier `a` of `Λ` and every number field
`F₀ ⊆ ℂ` there is a number field `B ⊇ F₀` containing `g₂, g₃` over which the scalar isogeny
`z ↦ a z` of `E_Λ` is defined: take the algebraic closure of `ℚ` in `ℂ`, descend there
(`existsUnique_descent_scalarIsogeny`), and adjoin the finitely many coefficients of the model.
As in Silverman, *Advanced Topics*, II.8, any such number field serves for the proof of the main
theorem of complex multiplication.

This is step (i-b5) of CM-4e in the CM main theorem plan.
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge.AnalyticCM

variable {L : PeriodPair}

theorem algebraicClosure_isIntegral_mem {z : ℂ} (hz : IsIntegral (algebraicClosure ℚ ℂ) z) :
    z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff'.2 (isIntegral_trans z hz)

/-- **The analytic CM endomorphism of `a` is defined over a number field containing `F₀`.** -/
theorem exists_numberField_descent (F₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₀]
    (h2 : IsAlgebraic ℚ L.g₂) (h3 : IsAlgebraic ℚ L.g₃) (a : ℂˣ)
    (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice) :
    ∃ (B : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ B) (h2B : L.g₂ ∈ B) (h3B : L.g₃ ∈ B),
      F₀ ≤ B ∧ ∃ ψ : Isogeny (latticeCurveOver L B h2B h3B).toAffine
          (latticeCurveOver L B h2B h3B).toAffine,
        ψ.map (algebraMap B ℂ) = scalarIsogeny a h := by
  classical
  set A := algebraicClosure ℚ ℂ
  have h2A : L.g₂ ∈ A := mem_algebraicClosure_iff.2 h2
  have h3A : L.g₃ ∈ A := mem_algebraicClosure_iff.2 h3
  have hA : ∀ z : ℂ, z ∉ L.lattice → (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ L.lattice) →
      L.weierstrassP z ∈ A := by
    rintro z hz ⟨N, hN, hNz⟩
    exact algebraicClosure_isIntegral_mem (isIntegral_weierstrassP_of_torsion L A h2A h3A hN hNz hz).1
  obtain ⟨N', D', hD'0, hND⟩ := exists_xRatFunc_model A hA a h
  set c := diffCoeff (Isogeny.Hom.ofIsogeny (scalarIsogeny a h))
  have hcint : IsIntegral ℤ c := by
    have := isIntegral_diffCoeff_analyticEnd (L := L) ⟨(a : ℂ), Submodule.mem_leftOrder_iff.mpr h⟩
    rwa [analyticEnd_mk] at this
  set N'' := N'.map (algebraMap A ℂ)
  set D'' := D'.map (algebraMap A ℂ)
  let S : Set ℂ := ({L.g₂, L.g₃, c} : Set ℂ) ∪ (N''.coeffs : Set ℂ) ∪ (D''.coeffs : Set ℂ)
  have hSfin : S.Finite := by
    refine ((Set.toFinite _).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hSA : ∀ x ∈ S, x ∈ A := by
    rintro x ((hx | hx) | hx)
    · rcases hx with rfl | rfl | rfl
      · exact h2A
      · exact h3A
      · exact algebraicClosure_isIntegral_mem hcint.tower_top
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
      rw [Polynomial.coeff_map]; exact (N'.coeff n).2
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
      rw [Polynomial.coeff_map]; exact (D'.coeff n).2
  have hSint : ∀ x ∈ S, IsIntegral ℚ x := fun x hx ↦
    (mem_algebraicClosure_iff.1 (hSA x hx)).isIntegral
  haveI : Finite S := hSfin.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin hSint
  set B := F₀ ⊔ IntermediateField.adjoin ℚ S
  have hSB : ∀ x ∈ S, x ∈ B := fun x hx ↦
    (le_sup_right : IntermediateField.adjoin ℚ S ≤ B) (IntermediateField.subset_adjoin ℚ S hx)
  have h2B : L.g₂ ∈ B := hSB _ (Or.inl (Or.inl (Or.inl rfl)))
  have h3B : L.g₃ ∈ B := hSB _ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have hcB : c ∈ B := hSB _ (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
  have hlift : ∀ p : ℂ[X], (∀ x ∈ p.coeffs, x ∈ S) → ∃ q : B[X], q.map (algebraMap B ℂ) = p := by
    intro p hp
    refine (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 fun n ↦ ?_)
    by_cases hn : p.coeff n = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    · exact ⟨⟨p.coeff n, hSB _ (hp _ (Polynomial.coeff_mem_coeffs hn))⟩, rfl⟩
  obtain ⟨NB, hNB⟩ := hlift N'' fun x hx ↦ Or.inl (Or.inr hx)
  obtain ⟨DB, hDB⟩ := hlift D'' fun x hx ↦ Or.inr hx
  have hDB0 : DB ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hDB
    exact hD'0 ((Polynomial.map_eq_zero_iff (algebraMap A ℂ).injective).mp hDB.symm)
  obtain ⟨ψ, hψ, -⟩ := existsUnique_descent_of_model B h2B h3B a h NB DB hDB0
    (by rw [hNB, hDB]; exact hND) hcB
  exact ⟨B, inferInstance, h2B, h3B, le_sup_left, ψ, hψ⟩

end VasiuICM.TauCetiBridge.AnalyticCM
