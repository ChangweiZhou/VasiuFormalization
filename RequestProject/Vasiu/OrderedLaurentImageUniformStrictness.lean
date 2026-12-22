import RequestProject.Vasiu.ProjectiveAdicFinitePiFiltration

/-! Uniform inverse-image filtration control for the ORIGINAL image
subcomplex inclusion, derived from the actual controlled homogeneous lifts.
No finite coefficient-module hypothesis is imposed on Laurent terms. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM

lemma linearMap_rangeSubtype_strict_of_lift
    {R M V : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (I : Ideal R) (F : M →ₗ[R] V) (k : ℕ)
    (hlift : ∀ n y, y ∈ I ^ (k+n) • (⊤ : Submodule R V) → y ∈ F.range →
      ∃ x : M, x ∈ I ^ n • (⊤ : Submodule R M) ∧ F x = y) :
    ∀ n (y : F.range), (y : V) ∈ I ^ (k+n) • (⊤ : Submodule R V) →
      y ∈ I ^ n • (⊤ : Submodule R F.range) := by
  intro n y hy
  obtain ⟨x,hx,hFx⟩ := hlift n y hy y.property
  have he : F.rangeRestrict x = y := by
    apply Subtype.ext
    exact hFx
  rw [← he]
  exact linearMap_mem_ideal_smul_top (I ^ n) F.rangeRestrict hx

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem orderedLaurentImageCochainInclusion_uniform_strict
    (I : Ideal R) (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ w x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d w →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e w) :
    ∃ k : ℕ, ∀ (w : ℤ) (q n : ℕ)
      (x : (orderedLaurentImageCochainComplex R N d e f hf w).X q),
      (orderedLaurentImageCochainInclusion R N d e f hf w).f q x ∈
        I ^ (k+n) • (⊤ : Submodule R ((orderedLaurentShiftedCochainComplex R N e w).X q)) →
      x ∈ I ^ n • (⊤ : Submodule R ((orderedLaurentImageCochainComplex R N d e f hf w).X q)) := by
  obtain ⟨k,hk⟩ := orderedLaurentShiftedMatrixTerm_uniform_adic_lift R N I d e f hf
  refine ⟨k,?_⟩
  intro w q n x hx
  apply linearMap_rangeSubtype_strict_of_lift I
    (orderedLaurentShiftedMatrixTerm R N d e f hf w (q+1)) k ?_ n x hx
  intro a y hy hr
  exact hk w (q+1) a y (by simpa only [Nat.add_comm] using! hy) hr

end VasiuICM
#print axioms VasiuICM.orderedLaurentImageCochainInclusion_uniform_strict
