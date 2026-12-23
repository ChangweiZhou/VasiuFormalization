import RequestProject.Vasiu.ModularCurveCMGaussianLocalDecomposition
import RequestProject.External.FLT.FiniteAdeleBaseChange

/-!
# The finite-adelic comparison map of the actual CM field

Informal source references.

* `Va3_src/Va3_2003.tex`, section 2.7 (the reflex norm and the canonical-model
  reciprocity law): the target of the reflex norm there is `T(A_f)` modulo the
  closure of `T(Q)`, while the source constructed in
  `ModularCurveCMReflexNormQuotient` is `(K ⊗_ℚ A_f)^×`.  Identifying those two
  sources is exactly the finite-adelic comparison begun here.
* `Vasiu_integral_models_streamlined.tex`, §2.1 and §9.2 (the canonical model and
  its special points), for which that reciprocity law is a prerequisite.

`CURRENT_FRONTIER.md` records, after the local decomposition
`K ⊗_ℚ ℚ_v ≅ ∏_{w ∣ v} K_w` of
`RequestProject/Vasiu/ModularCurveCMGaussianLocalDecomposition.lean`, the next
step of the CM/reflex-norm chain: *"identify this tensor source with the actual
finite ideles"*.  This module constructs the comparison map itself and proves
that it is compatible, place-block by place-block, with the already-proved local
decomposition — and that each place block of it is surjective.

The objects are the actual ones of this development: `K` is the CM field of
`CMCocharacterDescent` (the coefficient field `ℚ(i)` of the standard modular
Hodge cocharacter), `GaussianInt` is its ring of integers
(`CMGaussianArithmetic`), and the adèle rings are Mathlib's `FiniteAdeleRing`.

Main definitions and results.

* `VasiuICM.CMFiniteAdeleComparison.mapAdelesCM` — the ring homomorphism
  `A_{ℚ,f} →+* A_{K,f}` obtained from
  `RequestProject/External/FLT/FiniteAdeleBaseChange.lean`;
* `tensorMap` — the induced `K`-algebra homomorphism
  `K ⊗_ℚ A_{ℚ,f} →ₐ[K] A_{K,f}`, the comparison map whose bijectivity is the
  classical finite-adelic base change;
* `mapAdelesCM_continuous` — the base change is continuous for the
  restricted-product topologies;
* `blockProjection_tensorMap` — its block above a rational prime `v` is exactly
  the local decomposition map `K ⊗_ℚ ℚ_v → ∏_{w ∣ v} K_w` composed with
  evaluation of the rational adèle at `v`;
* `blockProjection_tensorMap_surjective` — consequently every element of
  `∏_{w ∣ v} K_w` is a block of an element of the image, for every rational
  prime `v`.

No global bijectivity, no topology, and no Artin/CM Galois-action statement is
claimed here.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open IsDedekindDomain
open scoped TensorProduct

namespace VasiuICM.CMFiniteAdeleComparison

open CMCocharacterDescent CMRestrictionOfScalars CMGaussianArithmetic CMGaussianWeakApproximation
open CMGaussianLocalDecomposition VasiuICM.AdicLocalProductComparison
open VasiuICM.FiniteAdeleBaseChange

/-- The finite adèles of `ℚ`. -/
abbrev RationalFiniteAdeles := FiniteAdeleRing ℤ ℚ

/-- The finite adèles of the actual CM field `K`, taken at its actual ring of
integers `GaussianInt` (`CMGaussianArithmetic`). -/
abbrev CMFiniteAdeles := FiniteAdeleRing GaussianInt K

/-- **The finite-adelic base-change homomorphism of the CM field**,
`A_{ℚ,f} →+* A_{K,f}`, obtained by assembling the local embeddings
`ℚ_v ↪ K_w` over all Gaussian primes `w`. -/
def mapAdelesCM : RationalFiniteAdeles →+* CMFiniteAdeles :=
  FiniteAdeleBaseChange.mapAdeles (A := ℤ) (B := GaussianInt) ℚ K

/-- The rational diagonal maps to the `K`-diagonal. -/
theorem mapAdelesCM_diagonal (t : ℚ) :
    mapAdelesCM (algebraMap ℚ RationalFiniteAdeles t) =
      algebraMap K CMFiniteAdeles (algebraMap ℚ K t) :=
  FiniteAdeleBaseChange.mapAdeles_diagonal (A := ℤ) (B := GaussianInt) ℚ K t

/-- **The finite-adelic base-change homomorphism of the CM field is
continuous.** -/
theorem mapAdelesCM_continuous : Continuous mapAdelesCM :=
  FiniteAdeleBaseChange.mapAdeles_continuous (A := ℤ) (B := GaussianInt) ℚ K

/-- The `ℚ`-algebra structure on the finite adèles of `K`, through the diagonal
`K → A_{K,f}`. -/
instance : Algebra ℚ CMFiniteAdeles := Algebra.compHom _ (algebraMap ℚ K)

instance : IsScalarTower ℚ K CMFiniteAdeles := IsScalarTower.of_algebraMap_eq' rfl

/-- The base-change homomorphism as a homomorphism of `ℚ`-algebras. -/
def mapAdelesCMAlg : RationalFiniteAdeles →ₐ[ℚ] CMFiniteAdeles where
  __ := mapAdelesCM
  commutes' t := mapAdelesCM_diagonal t

@[simp]
theorem mapAdelesCMAlg_apply (x : RationalFiniteAdeles) :
    mapAdelesCMAlg x = mapAdelesCM x := rfl

/-- **The finite-adelic comparison map of the CM field**,
`K ⊗_ℚ A_{ℚ,f} →ₐ[K] A_{K,f}`: on a pure tensor `x ⊗ a` it is the product of the
diagonal image of `x` with the base change of `a`.

This is the map whose bijectivity is the classical identification of the tensor
source of the reflex norm with the actual finite ideles of `K`. -/
def tensorMap : K ⊗[ℚ] RationalFiniteAdeles →ₐ[K] CMFiniteAdeles :=
  Algebra.TensorProduct.lift (Algebra.ofId K CMFiniteAdeles) mapAdelesCMAlg
    (fun _ _ => mul_comm _ _)

@[simp]
theorem tensorMap_tmul (x : K) (a : RationalFiniteAdeles) :
    tensorMap (x ⊗ₜ[ℚ] a) = algebraMap K CMFiniteAdeles x * mapAdelesCM a := rfl

/-- The block of the finite adèles of `K` above a rational prime `v`: the tuple
of coordinates at the Gaussian primes over `v`. -/
def blockProjection (v : HeightOneSpectrum ℤ) :
    CMFiniteAdeles →ₐ[K] GaussianLocalProduct v where
  toFun x := fun i => x (primeAbove v i)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem blockProjection_apply (v : HeightOneSpectrum ℤ) (x : CMFiniteAdeles)
    (i : v.asIdeal.primesOver GaussianInt) :
    blockProjection v x i = x (primeAbove v i) := rfl

/-- The map `K ⊗_ℚ A_{ℚ,f} → K ⊗_ℚ ℚ_v` induced by evaluation of a rational
adèle at the place `v`. -/
def tensorEvalPlace (v : HeightOneSpectrum ℤ) :
    K ⊗[ℚ] RationalFiniteAdeles →ₐ[K] K ⊗[ℚ] v.adicCompletion ℚ :=
  Algebra.TensorProduct.map (AlgHom.id K K) (evalPlaceAlg ℤ ℚ v)

@[simp]
theorem tensorEvalPlace_tmul (v : HeightOneSpectrum ℤ) (x : K) (a : RationalFiniteAdeles) :
    tensorEvalPlace v (x ⊗ₜ[ℚ] a) = x ⊗ₜ[ℚ] (a v) := rfl

/-- **The comparison map is compatible with the local decomposition.**

Above a rational prime `v`, the block of `tensorMap` is exactly the local
decomposition map `K ⊗_ℚ ℚ_v → ∏_{w ∣ v} K_w` of
`ModularCurveCMGaussianLocalDecomposition`, precomposed with evaluation of the
rational adèle at `v`. -/
theorem blockProjection_tensorMap (v : HeightOneSpectrum ℤ)
    (z : K ⊗[ℚ] RationalFiniteAdeles) :
    blockProjection v (tensorMap z) =
      gaussianLocalDecompositionMap v (tensorEvalPlace v z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x a =>
    funext i
    have h := FiniteAdeleBaseChange.mapAdeles_apply_of_comap (A := ℤ) (B := GaussianInt)
      ℚ K v (primeAbove v i) (comap_primeAbove v i) a
    show algebraMap K ((primeAbove v i).adicCompletion K) x * mapAdelesCM a (primeAbove v i) =
      algebraMap K ((primeAbove v i).adicCompletion K) x *
        CMValuationBaseChange.completionEmbedding v (primeAbove v i) (comap_primeAbove v i)
          (algebraMap ℤ GaussianInt).injective_int ℚ K (a v)
    rw [mapAdelesCM, h]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Evaluation of a rational adèle at `v`, extended to the tensor source, is
surjective onto `K ⊗_ℚ ℚ_v`. -/
theorem tensorEvalPlace_surjective (v : HeightOneSpectrum ℤ) :
    Function.Surjective (tensorEvalPlace v) := by
  intro u
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x c =>
    obtain ⟨a, ha⟩ := evalPlace_surjective ℤ ℚ v c
    refine ⟨x ⊗ₜ[ℚ] a, ?_⟩
    rw [tensorEvalPlace_tmul, ← ha]
    rfl
  | add s t hs ht =>
    obtain ⟨z₁, h₁⟩ := hs
    obtain ⟨z₂, h₂⟩ := ht
    exact ⟨z₁ + z₂, by rw [map_add (tensorEvalPlace v) z₁ z₂, h₁, h₂]⟩

/-- **Every block of the finite adèles of the CM field is reached.**

For every rational prime `v`, every element of `∏_{w ∣ v} K_w` is the block above
`v` of an element in the image of the comparison map `K ⊗_ℚ A_{ℚ,f} → A_{K,f}`.
This is the global consequence of the proved local decomposition
(`gaussianLocalDecompositionMap_surjective`, itself the density plus
finite-dimensional closedness argument) together with surjectivity of evaluation
of a rational adèle at a single place. -/
theorem blockProjection_tensorMap_surjective (v : HeightOneSpectrum ℤ) :
    Function.Surjective (fun z : K ⊗[ℚ] RationalFiniteAdeles =>
      blockProjection v (tensorMap z)) := by
  intro y
  obtain ⟨u, hu⟩ := gaussianLocalDecompositionMap_surjective v y
  obtain ⟨z, hz⟩ := tensorEvalPlace_surjective v u
  refine ⟨z, ?_⟩
  show blockProjection v (tensorMap z) = y
  rw [blockProjection_tensorMap, hz, hu]

/-! ## Injectivity of the comparison map -/

/-- The `i`-th rational coordinate of the tensor source, taken in the `ℚ`-basis
`cmFieldBasis` of the CM field: on a pure tensor `x ⊗ a` it is
`(coordinate of x) • a`. -/
def coordProj (i : Fin 2) :
    K ⊗[ℚ] RationalFiniteAdeles →ₗ[ℚ] RationalFiniteAdeles :=
  (TensorProduct.lid ℚ RationalFiniteAdeles).toLinearMap ∘ₗ
    TensorProduct.map (cmFieldBasis.coord i) LinearMap.id

@[simp]
theorem coordProj_tmul (i : Fin 2) (x : K) (a : RationalFiniteAdeles) :
    coordProj i (x ⊗ₜ[ℚ] a) = cmFieldBasis.coord i x • a := rfl

/-- The same rational coordinate on the local tensor source `K ⊗_ℚ ℚ_v`. -/
def coordProjLocal (v : HeightOneSpectrum ℤ) (i : Fin 2) :
    K ⊗[ℚ] v.adicCompletion ℚ →ₗ[ℚ] v.adicCompletion ℚ :=
  (TensorProduct.lid ℚ (v.adicCompletion ℚ)).toLinearMap ∘ₗ
    TensorProduct.map (cmFieldBasis.coord i) LinearMap.id

@[simp]
theorem coordProjLocal_tmul (v : HeightOneSpectrum ℤ) (i : Fin 2) (x : K)
    (c : v.adicCompletion ℚ) :
    coordProjLocal v i (x ⊗ₜ[ℚ] c) = cmFieldBasis.coord i x • c := rfl

/-- Every element of the tensor source is the sum of its basis coordinates. -/
theorem sum_coordProj (z : K ⊗[ℚ] RationalFiniteAdeles) :
    ∑ i, cmFieldBasis i ⊗ₜ[ℚ] coordProj i z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x a =>
    have hx : ∑ i, cmFieldBasis.coord i x • cmFieldBasis i = x :=
      cmFieldBasis.sum_repr x
    calc ∑ i, cmFieldBasis i ⊗ₜ[ℚ] (cmFieldBasis.coord i x • a)
        = ∑ i, (cmFieldBasis.coord i x • cmFieldBasis i) ⊗ₜ[ℚ] a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = (∑ i, cmFieldBasis.coord i x • cmFieldBasis i) ⊗ₜ[ℚ] a := by
          rw [TensorProduct.sum_tmul]
      _ = x ⊗ₜ[ℚ] a := by rw [hx]
  | add s t hs ht =>
    have hsplit : ∀ i : Fin 2, cmFieldBasis i ⊗ₜ[ℚ] coordProj i (s + t) =
        cmFieldBasis i ⊗ₜ[ℚ] coordProj i s + cmFieldBasis i ⊗ₜ[ℚ] coordProj i t := by
      intro i
      rw [map_add, TensorProduct.tmul_add]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, hs, ht]

/-- Taking a rational coordinate commutes with evaluating the rational adèle at a
place. -/
theorem coordProj_apply_place (v : HeightOneSpectrum ℤ) (i : Fin 2)
    (z : K ⊗[ℚ] RationalFiniteAdeles) :
    coordProj i z v = coordProjLocal v i (tensorEvalPlace v z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    rfl
  | tmul x a =>
    rw [tensorEvalPlace_tmul, coordProj_tmul, coordProjLocal_tmul]
    exact map_smul (evalPlaceAlg ℤ ℚ v) (cmFieldBasis.coord i x) a
  | add s t hs ht =>
    rw [map_add, map_add, map_add]
    show coordProj i s v + coordProj i t v = _
    rw [hs, ht]

/-- **The finite-adelic comparison map of the CM field is injective.**

If `tensorMap z = 0` then every place block of `z` dies, hence — by injectivity
of the local decomposition `K ⊗_ℚ ℚ_v ≅ ∏_{w ∣ v} K_w`, proved in
`ModularCurveCMGaussianLocalDecomposition` — every local image
`K ⊗_ℚ ℚ_v` of `z` vanishes, hence every rational coordinate of `z` is an adèle
all of whose coordinates vanish, hence `z = 0`. -/
theorem tensorMap_injective : Function.Injective tensorMap := by
  have key : ∀ z : K ⊗[ℚ] RationalFiniteAdeles, tensorMap z = 0 → z = 0 := by
    intro z hz
    have hlocal : ∀ v : HeightOneSpectrum ℤ, tensorEvalPlace v z = 0 := by
      intro v
      have hb : gaussianLocalDecompositionMap v (tensorEvalPlace v z) = 0 := by
        rw [← blockProjection_tensorMap, hz, map_zero]
      have := (gaussianLocalDecompositionMap_bijective v).1
        (by rw [hb, map_zero] : gaussianLocalDecompositionMap v (tensorEvalPlace v z) =
          gaussianLocalDecompositionMap v 0)
      exact this
    have hcoord : ∀ i, coordProj i z = 0 := by
      intro i
      ext v
      rw [coordProj_apply_place, hlocal v, map_zero]
      rfl
    rw [← sum_coordProj z]
    simp [hcoord]
  intro z₁ z₂ h
  have hsub : z₁ - z₂ = 0 := key _ (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp hsub

end VasiuICM.CMFiniteAdeleComparison
