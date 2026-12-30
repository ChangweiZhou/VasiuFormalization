import RequestProject.Bridge.TauCetiAnalyticCMDescent
import RequestProject.Bridge.TauCetiAnalyticIsogenyDescent

/-!
# Descent of analytic CM endomorphisms to number fields

For a lattice with algebraic `g₂, g₃` and a multiplier `a`, there is a finite set `S` of algebraic
numbers such that the scalar isogeny `z ↦ a z` descends to every subfield `F ⊆ ℂ` containing
`g₂, g₃` and `S`: take the model of `x ∘ [a]` over the algebraic numbers and its finitely many
coefficients, and the differential constant.
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge.AnalyticCM

variable {L : PeriodPair}

theorem isIntegral_algebraicClosure_mem {z : ℂ} (hz : IsIntegral (algebraicClosure ℚ ℂ) z) :
    z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff'.2 (isIntegral_trans z hz)

theorem exists_finset_descent_scalarIsogeny (hg2 : IsAlgebraic ℚ L.g₂) (hg3 : IsAlgebraic ℚ L.g₃)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice) :
    ∃ S : Finset ℂ, (∀ s ∈ S, IsAlgebraic ℚ s) ∧
      ∀ (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F), (∀ s ∈ S, s ∈ F) →
        ∃ ψ : Isogeny (latticeCurveOver L F h2 h3).toAffine (latticeCurveOver L F h2 h3).toAffine,
          ψ.map (algebraMap F ℂ) = scalarIsogeny a h := by
  classical
  set A := algebraicClosure ℚ ℂ
  have h2A : L.g₂ ∈ A := mem_algebraicClosure_iff.2 hg2
  have h3A : L.g₃ ∈ A := mem_algebraicClosure_iff.2 hg3
  have hA : ∀ z : ℂ, z ∉ L.lattice → (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ L.lattice) →
      L.weierstrassP z ∈ A := by
    rintro z hz ⟨N, hN, hNz⟩
    exact isIntegral_algebraicClosure_mem
      (isIntegral_weierstrassP_of_torsion L A h2A h3A hN hNz hz).1
  obtain ⟨N', D', hD'0, hND⟩ := exists_xRatFunc_model A hA a h
  set c := diffCoeff (Isogeny.Hom.ofIsogeny (scalarIsogeny a h))
  have hcint : IsIntegral ℤ c := by
    have := isIntegral_diffCoeff_analyticEnd (L := L) ⟨(a : ℂ), Submodule.mem_leftOrder_iff.mpr h⟩
    rwa [analyticEnd_mk] at this
  have hcA : c ∈ A := isIntegral_algebraicClosure_mem hcint.tower_top
  have halg : ∀ x : A, IsAlgebraic ℚ (x : ℂ) := fun x ↦ mem_algebraicClosure_iff.1 x.2
  refine ⟨(N'.map (algebraMap A ℂ)).coeffs ∪ (D'.map (algebraMap A ℂ)).coeffs ∪ {c}, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hs
      rw [coeff_map]; exact halg _
    · obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hs
      rw [coeff_map]; exact halg _
    · exact mem_algebraicClosure_iff.1 hcA
  intro F h2 h3 hS
  have hlift : ∀ P : A[X], (∀ s ∈ (P.map (algebraMap A ℂ)).coeffs, s ∈ F) →
      ∃ Q : F[X], Q.map (algebraMap F ℂ) = P.map (algebraMap A ℂ) := by
    intro P hP
    have : P.map (algebraMap A ℂ) ∈ lifts (algebraMap F ℂ) := by
      rw [lifts_iff_coeffs_subset_range]
      intro s hs
      exact ⟨⟨s, hP s hs⟩, rfl⟩
    exact (mem_lifts _).1 this
  obtain ⟨NF, hNF⟩ := hlift N' fun s hs ↦ hS s (by simp [hs])
  obtain ⟨DF, hDF⟩ := hlift D' fun s hs ↦ hS s (by simp [hs])
  have hDF0 : DF ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero_iff (algebraMap A ℂ).injective] at hDF
    exact hD'0 hDF
  have hcF : c ∈ F := hS c (by simp)
  obtain ⟨ψ, hψ, -⟩ := existsUnique_descent_of_model F h2 h3 a h NF DF hDF0
    (by rw [hNF, hDF]; exact hND) hcF
  exact ⟨ψ, hψ⟩

/-- **Two-curve version**: a scalar isogeny `ℂ/Λ → ℂ/Λ'` of lattices with algebraic invariants
descends to every subfield containing the invariants and a finite set of algebraic numbers. -/
theorem exists_finset_descent_scalarIsogeny₂ {L' : PeriodPair} (hg2 : IsAlgebraic ℚ L.g₂)
    (hg3 : IsAlgebraic ℚ L.g₃) (hg2' : IsAlgebraic ℚ L'.g₂) (hg3' : IsAlgebraic ℚ L'.g₃)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    ∃ S : Finset ℂ, (∀ s ∈ S, IsAlgebraic ℚ s) ∧
      ∀ (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) (h2' : L'.g₂ ∈ F)
        (h3' : L'.g₃ ∈ F), (∀ s ∈ S, s ∈ F) →
        ∃ ψ : Isogeny (latticeCurveOver L F h2 h3).toAffine
            (latticeCurveOver L' F h2' h3').toAffine,
          ψ.map (algebraMap F ℂ) = scalarIsogeny a h := by
  classical
  set A := algebraicClosure ℚ ℂ
  have hAc : ∀ z : ℂ, IsIntegral A z → z ∈ A := fun z hz ↦ isIntegral_algebraicClosure_mem hz
  have hA : ∀ (M : PeriodPair) (hM2 : M.g₂ ∈ A) (hM3 : M.g₃ ∈ A) (z : ℂ), z ∉ M.lattice →
      (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ M.lattice) → M.weierstrassP z ∈ A := by
    rintro M hM2 hM3 z hz ⟨N, hN, hNz⟩
    exact hAc _ (isIntegral_weierstrassP_of_torsion M A hM2 hM3 hN hNz hz).1
  have h2A : L.g₂ ∈ A := mem_algebraicClosure_iff.2 hg2
  have h3A : L.g₃ ∈ A := mem_algebraicClosure_iff.2 hg3
  have h2A' : L'.g₂ ∈ A := mem_algebraicClosure_iff.2 hg2'
  have h3A' : L'.g₃ ∈ A := mem_algebraicClosure_iff.2 hg3'
  obtain ⟨N', D', hD'0, hND⟩ :=
    exists_xRatFunc_model₂ A (hA L h2A h3A) (hA L' h2A' h3A') a h
  obtain ⟨c, hc, hcu⟩ :=
    (scalarIsogeny a h).existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  have hcA : c ∈ A := pullbackConst_mem A hAc a h N' D' hD'0 hND hc
  have halg : ∀ x : A, IsAlgebraic ℚ (x : ℂ) := fun x ↦ mem_algebraicClosure_iff.1 x.2
  refine ⟨(N'.map (algebraMap A ℂ)).coeffs ∪ (D'.map (algebraMap A ℂ)).coeffs ∪ {c}, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hs
      rw [coeff_map]; exact halg _
    · obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hs
      rw [coeff_map]; exact halg _
    · exact mem_algebraicClosure_iff.1 hcA
  intro F h2 h3 h2' h3' hS
  have hlift : ∀ P : A[X], (∀ s ∈ (P.map (algebraMap A ℂ)).coeffs, s ∈ F) →
      ∃ Q : F[X], Q.map (algebraMap F ℂ) = P.map (algebraMap A ℂ) := by
    intro P hP
    have : P.map (algebraMap A ℂ) ∈ lifts (algebraMap F ℂ) := by
      rw [lifts_iff_coeffs_subset_range]
      intro s hs
      exact ⟨⟨s, hP s hs⟩, rfl⟩
    exact (mem_lifts _).1 this
  obtain ⟨NF, hNF⟩ := hlift N' fun s hs ↦ hS s (by simp [hs])
  obtain ⟨DF, hDF⟩ := hlift D' fun s hs ↦ hS s (by simp [hs])
  have hDF0 : DF ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero_iff (algebraMap A ℂ).injective] at hDF
    exact hD'0 hDF
  have hcF : c ∈ F := hS c (by simp)
  obtain ⟨ψ, hψ, -⟩ := existsUnique_descent_scalarIsogeny₂_of_model F h2 h3 h2' h3' a h NF DF hDF0
    (by rw [hNF, hDF]; exact hND) (fun c' hc' ↦ (hcu c' hc') ▸ hcF)
  exact ⟨ψ, hψ⟩

end VasiuICM.TauCetiBridge.AnalyticCM
