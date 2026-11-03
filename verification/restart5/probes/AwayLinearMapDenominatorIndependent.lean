import RequestProject.Reuse.AwayLinearMapDenominator

example {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [Module.FinitePresentation A P] (t : A) (n : ℕ)
    (g : P →ₗ[A] (Fin n → Localization.Away t)) :
    ∃ (N : ℕ) (h : P →ₗ[A] (Fin n → A)),
      ∀ z j, algebraMap A (Localization.Away t) (h z j) =
        algebraMap A (Localization.Away t) (t ^ N) * g z j :=
  VasiuICM.away_linearMap_common_denominator t n g

/-- Independent consumer checks the equivalent literal linear-map equation. -/
theorem checked_away_linearMap_equation
    {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [Module.FinitePresentation A P] (t : A) (n : ℕ)
    (g : P →ₗ[A] (Fin n → Localization.Away t)) :
    ∃ (N : ℕ) (h : P →ₗ[A] (Fin n → A)),
      (LinearMap.pi (fun j : Fin n =>
        (Algebra.linearMap A (Localization.Away t)).comp (LinearMap.proj j))).comp h =
        (t ^ N) • g := by
  obtain ⟨N, h, he⟩ := VasiuICM.away_linearMap_common_denominator t n g
  refine ⟨N, h, ?_⟩
  ext z j
  change algebraMap A (Localization.Away t) (h z j) = (t ^ N) • g z j
  simpa only [Algebra.smul_def] using he z j

#print axioms VasiuICM.away_linearMap_common_denominator
#print axioms checked_away_linearMap_equation
