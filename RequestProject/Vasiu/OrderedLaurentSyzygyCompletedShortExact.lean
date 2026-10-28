import RequestProject.Vasiu.OrderedLaurentKernelUniformStrictness
import RequestProject.Vasiu.CoefficientCompletionCochainFunctor
import RequestProject.Vasiu.OrderedLaurentImageHomologyFinite

/-! Completion preserves the ACTUAL polynomial syzygy kernel/free/kernel
and kernel/free/image rows. This is not yet completion of cohomology. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable (d : ι → ℤ) (e : κ → ℤ) (a : τ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (g : (κ → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (τ → MvPolynomial (Fin N) R))
variable (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
variable (hg : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n →
  g x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a n)
variable (hex : Function.Exact f g) (n : ℤ)

variable [IsNoetherianRing R]

theorem orderedLaurentKernelShortComplex_completed_shortExact (I : Ideal R) :
    ((orderedLaurentKernelShortComplex R N d e a f g hf hg hex n).map
      ((coefficientCompletionFunctor R I).mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact := by
  let S := orderedLaurentKernelShortComplex R N d e a f g hf hg hex n
  apply coefficientCompletion_shortExact_of_degreewise_exact R I S
  obtain ⟨k,hk⟩ := orderedLaurentKernelCochainInclusion_uniform_strict R N I d e f hf
  have hS := orderedLaurentKernelShortComplex_shortExact R N d e a f g hf hg hex n
  intro q
  have hdegree := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS q
  have hstrict : ∀ b x, (S.f.f q).hom x ∈ I ^ (k+b) • (⊤ : Submodule R (S.X₂.X q)) →
      x ∈ I ^ b • (⊤ : Submodule R (S.X₁.X q)) := hk n q
  have hexact : Function.Exact (S.f.f q).hom (S.g.f q).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hdegree.exact
  have hsurj : Function.Surjective (S.g.f q).hom := hdegree.moduleCat_surjective_g
  exact ⟨adicCompletion_map_injective_of_uniform_strict I (S.f.f q).hom k hstrict,
    adicCompletion_map_exact_of_uniform_strict hexact hsurj hstrict,
    AdicCompletion.map_surjective I hsurj⟩

theorem orderedLaurentImageShortComplex_completed_shortExact (I : Ideal R) :
    ((orderedLaurentImageShortComplex R N d e f hf n).map
      ((coefficientCompletionFunctor R I).mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact := by
  let S := orderedLaurentImageShortComplex R N d e f hf n
  apply coefficientCompletion_shortExact_of_degreewise_exact R I S
  obtain ⟨k,hk⟩ := orderedLaurentKernelCochainInclusion_uniform_strict R N I d e f hf
  have hS := orderedLaurentImageShortComplex_shortExact R N d e f hf n
  intro q
  have hdegree := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS q
  have hstrict : ∀ b x, (S.f.f q).hom x ∈ I ^ (k+b) • (⊤ : Submodule R (S.X₂.X q)) →
      x ∈ I ^ b • (⊤ : Submodule R (S.X₁.X q)) := hk n q
  have hexact : Function.Exact (S.f.f q).hom (S.g.f q).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hdegree.exact
  have hsurj : Function.Surjective (S.g.f q).hom := hdegree.moduleCat_surjective_g
  exact ⟨adicCompletion_map_injective_of_uniform_strict I (S.f.f q).hom k hstrict,
    adicCompletion_map_exact_of_uniform_strict hexact hsurj hstrict,
    AdicCompletion.map_surjective I hsurj⟩

end VasiuICM
#print axioms VasiuICM.orderedLaurentKernelShortComplex_completed_shortExact
#print axioms VasiuICM.orderedLaurentImageShortComplex_completed_shortExact
