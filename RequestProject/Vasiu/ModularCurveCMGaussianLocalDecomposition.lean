import RequestProject.Vasiu.ModularCurveCMGaussianWeakApproximation
import RequestProject.Verified.AdicLocalProductComparison
import RequestProject.Verified.AdicLocalDecompositionIso

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The local decomposition of the actual CM field at a rational prime

This is the next step of the finite-idelic comparison recorded in
`CURRENT_FRONTIER.md`: *"prove the local decomposition `K ⊗_ℚ ℚ_p` into the
product of the completions at Gaussian primes above `p`"*, and then *"assemble
the local maps on that exact index and prove surjectivity by finite-dimensional
closedness of the image, which contains the now-proved dense K-diagonal"*.

The index is Mathlib's actual finite set of Gaussian primes over the rational
prime `v`, the same index at which
`VasiuICM.CMGaussianWeakApproximation.diagonal_dense_above` proves density of
the diagonal.  The comparison map is the assembled one of
`RequestProject/Verified/AdicLocalProductComparison.lean`, built from the actual
completion embeddings, and here it is proved **surjective** on the actual CM
field `K` of `CMCocharacterDescent`.

Injectivity of the comparison (equivalently `∑_{w ∣ v} [K_w : ℚ_v] = 2`) is also
proved here, by the local dimension count of
`RequestProject/Verified/AdicLocalDecompositionIso.lean`, so the comparison map
is a **bijection**.  The finite-idelic identification and the CM Galois-action
(Artin) theorem remain open.
-/

noncomputable section

open IsDedekindDomain
open scoped TensorProduct

namespace VasiuICM.CMGaussianLocalDecomposition

open CMCocharacterDescent CMGaussianArithmetic CMGaussianWeakApproximation
open VasiuICM.AdicLocalProductComparison

/-- Every Gaussian prime above `v` contracts to `v`: the contraction clause of
the `primesOver` index, in the form required by the completion embeddings. -/
theorem comap_primeAbove (v : HeightOneSpectrum ℤ)
    (w : v.asIdeal.primesOver GaussianInt) :
    Ideal.comap (algebraMap ℤ GaussianInt) (primeAbove v w).asIdeal = v.asIdeal :=
  (w.property.2.over).symm

/-- The product `∏_{w ∣ v} K_w` of the completions of the actual CM field at the
Gaussian primes above the rational prime `v`. -/
abbrev GaussianLocalProduct (v : HeightOneSpectrum ℤ) :=
  LocalProduct (primeAbove v) K

/-- The local comparison map `K ⊗_ℚ ℚ_v → ∏_{w ∣ v} K_w` at the actual index of
Gaussian primes above `v`. -/
def gaussianLocalDecompositionMap (v : HeightOneSpectrum ℤ) :
    K ⊗[ℚ] v.adicCompletion ℚ →ₐ[K] GaussianLocalProduct v :=
  localDecompositionMap (L := K) v (primeAbove v) (comap_primeAbove v)
    (algebraMap ℤ GaussianInt).injective_int

/-- **Surjectivity of the local decomposition of the actual CM field.**  The
comparison `K ⊗_ℚ ℚ_v → ∏_{w ∣ v} K_w` at the actual finite index of Gaussian
primes above `v` is surjective: its image is the `ℚ_v`-span of the diagonal
image of a `ℚ`-basis of `K`, hence closed, and it contains the diagonal image of
`K`, which is dense by `diagonal_dense_above`. -/
theorem gaussianLocalDecompositionMap_surjective (v : HeightOneSpectrum ℤ) :
    Function.Surjective (gaussianLocalDecompositionMap v) :=
  localDecompositionMap_surjective (L := K) v (primeAbove v) (comap_primeAbove v)
    (algebraMap ℤ GaussianInt).injective_int (diagonal_dense_above v)

/-- Every prime of the Gaussian integers contracting to `v` occurs in the index
`v.asIdeal.primesOver GaussianInt` used above: the completeness clause of the
index needed for the fundamental identity `∑_{w ∣ v} e_w f_w = [K : ℚ]`. -/
theorem exists_primeAbove_eq (v : HeightOneSpectrum ℤ) (w : HeightOneSpectrum GaussianInt)
    (hw : Ideal.comap (algebraMap ℤ GaussianInt) w.asIdeal = v.asIdeal) :
    ∃ i, primeAbove v i = w :=
  ⟨⟨w.asIdeal, w.isPrime, ⟨hw.symm⟩⟩, HeightOneSpectrum.ext rfl⟩

/-- **The local decomposition of the actual CM field is bijective**, i.e.
`K ⊗_ℚ ℚ_v ≅ ∏_{w ∣ v} K_w` at the actual finite index of Gaussian primes above
the rational prime `v`.  This is the local decomposition demanded by the
CM/idelic comparison of `CURRENT_FRONTIER.md`: surjectivity is the density plus
finite-dimensional closedness argument, injectivity the local dimension sum
`∑_{w ∣ v} e_w f_w = [K : ℚ]`. -/
theorem gaussianLocalDecompositionMap_bijective (v : HeightOneSpectrum ℤ) :
    Function.Bijective (gaussianLocalDecompositionMap v) :=
  VasiuICM.AdicLocalDecomposition.localDecompositionMap_bijective (L := K) v (primeAbove v)
    (primeAbove_injective v) (comap_primeAbove v) (exists_primeAbove_eq v)
    (algebraMap ℤ GaussianInt).injective_int (diagonal_dense_above v)

/-- **The local decomposition isomorphism of the actual CM field**
`K ⊗_ℚ ℚ_v ≃ ∏_{w ∣ v} K_w`, at the actual finite index of Gaussian primes above
the rational prime `v`. -/
def gaussianLocalDecompositionAlgEquiv (v : HeightOneSpectrum ℤ) :
    K ⊗[ℚ] v.adicCompletion ℚ ≃ₐ[K] GaussianLocalProduct v :=
  VasiuICM.AdicLocalDecomposition.localDecompositionAlgEquiv (L := K) v (primeAbove v)
    (primeAbove_injective v) (comap_primeAbove v) (exists_primeAbove_eq v)
    (algebraMap ℤ GaussianInt).injective_int (diagonal_dense_above v)

end VasiuICM.CMGaussianLocalDecomposition
