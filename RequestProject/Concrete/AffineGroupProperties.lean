import RequestProject.Concrete.AffineGroupBaseChange
import RequestProject.Concrete.LaurentPowerMap
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Actual flatness, smoothness and fppf surjectivity for represented affine groups

The corrected AE.3 descent packages historically carried caller-selected
predicates named “smooth” and “reductive”.  Smoothness needs no such predicate:
for an affine group represented by a coordinate algebra it is the standard
`Algebra.Smooth` property of that algebra.  This module records the property,
its implication to flatness, and stability under scalar extension.

The same is true of **fppf surjectivity** of a morphism, which used to be the
field `RepresentedGroupBoundary.IsFppfSurjective` (a structure now retired
altogether), i.e. a predicate chosen by
the caller.  Under the anti-equivalence "affine group scheme ↔ commutative Hopf
algebra" a morphism `φ : G → H` *is* its coordinate map
`φ♯ : O(H) →ₐc[k] O(G)`, and "`φ` is an fppf epimorphism" is the actual
statement that `O(G)` is a faithfully flat, finitely presented `O(H)`-algebra
along `φ♯`.  Both halves are Mathlib properties of the actual coordinate ring
map: `RingHom.FaithfullyFlat` and `RingHom.FinitePresentation`.

Main declarations of the fppf part:

* `AffineGroupHopf.Hom.coordAlgHom` / `coordRingHom` — the coordinate map of a
  morphism as an algebra, resp. ring, homomorphism;
* `AffineGroupHopf.Hom.IsFppfSurjective` — the definition;
* `IsFppfSurjective.id`, `IsFppfSurjective.comp`, `IsFppfSurjective.baseChange`
  — the stability properties the consumers need;
* `IsFppfSurjective.coord_injective` — an fppf epimorphism of affine groups has
  an injective coordinate map (faithfully flat ring maps are injective);
* `AffineGroupHopf.multiplicativeGroup_power_isFppfSurjective` — **positive
  witness**: the `n`-th power map of `𝔾ₘ` is an fppf epimorphism;
* `AffineGroupHopf.not_isFppfSurjective_mu_inclusion` — **negative witness**:
  the inclusion `μₙ ↪ 𝔾ₘ` is not.
-/

namespace VasiuICM

universe u v w

open scoped TensorProduct

namespace AffineGroupHopf

variable {R : Type u} [CommRing R]

/-- Actual flatness of a represented affine group over its base. -/
abbrev IsFlat (G : AffineGroupHopf.{u, v} R) : Prop :=
  Module.Flat R G.Coord

/-- Actual smoothness of a represented affine group over its base. -/
abbrev IsSmooth (G : AffineGroupHopf.{u, v} R) : Prop :=
  Algebra.Smooth R G.Coord

/-- The underlying affine scheme of a represented affine group is connected.

This is stated on the actual prime spectrum of the coordinate ring. -/
def IsConnected (G : AffineGroupHopf.{u, v} R) : Prop :=
  ConnectedSpace (PrimeSpectrum G.Coord)

/-- The fibres of a represented affine group are connected after every
field-valued scalar extension of the base.

For an affine group represented by `G.Coord`, the fibre over a field-valued
point `R → K` is represented by the actual tensor-product coordinate algebra
`K ⊗[R] G.Coord`. -/
def HasConnectedFibres (G : AffineGroupHopf.{u, v} R) : Prop :=
  ∀ (K : Type v) [Field K] [Algebra R K],
    ConnectedSpace (PrimeSpectrum (K ⊗[R] G.Coord))

/-- Connected fibres are invariant under an `R`-algebra equivalence of the
coordinate rings of represented affine groups. -/
theorem HasConnectedFibres.of_coordAlgEquiv {G H : AffineGroupHopf.{u, v} R}
    (hG : G.HasConnectedFibres) (e : G.Coord ≃ₐ[R] H.Coord) :
    H.HasConnectedFibres := by
  intro K _ _
  have hconn : ConnectedSpace (PrimeSpectrum (K ⊗[R] G.Coord)) := hG K
  let eK : (K ⊗[R] G.Coord) ≃+* (K ⊗[R] H.Coord) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[R] K) e).toRingEquiv
  let hspec : PrimeSpectrum (K ⊗[R] G.Coord) ≃ₜ
      PrimeSpectrum (K ⊗[R] H.Coord) :=
    PrimeSpectrum.homeomorphOfRingEquiv eK
  exact hspec.surjective.connectedSpace hspec.continuous

/-- Smooth represented affine groups are flat. -/
theorem IsSmooth.isFlat {G : AffineGroupHopf.{u, v} R}
    (h : G.IsSmooth) : G.IsFlat := by
  letI : Algebra.Smooth R G.Coord := h
  exact Algebra.Smooth.flat R G.Coord

/-- Smoothness is preserved by arbitrary scalar extension. -/
theorem IsSmooth.baseChange {G : AffineGroupHopf.{u, v} R}
    (h : G.IsSmooth) (S : Type w) [CommRing S] [Algebra R S] :
    (G.baseChange S).IsSmooth := by
  letI : Algebra.Smooth R G.Coord := h
  change Algebra.Smooth S (S ⊗[R] G.Coord)
  exact inferInstance

/-- Flatness is preserved by arbitrary scalar extension. -/
theorem IsFlat.baseChange {G : AffineGroupHopf.{u, v} R}
    (h : G.IsFlat) (S : Type w) [CommRing S] [Algebra R S] :
    (G.baseChange S).IsFlat :=
  Module.Flat.baseChange R S G.Coord

/-! ## fppf surjectivity of a morphism -/

section Fppf

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Hom

variable {G H K : AffineGroupHopf.{u, v} R}

/-- The coordinate map `O(H) → O(G)` of a morphism of affine groups, as an
algebra homomorphism.  A morphism *is* its coordinate map; this only forgets
the coalgebra half of the `BialgHom`. -/
def coordAlgHom (φ : AffineGroupHopf.Hom G H) : H.Coord →ₐ[R] G.Coord :=
  AlgHomClass.toAlgHom φ

@[simp]
theorem coordAlgHom_apply (φ : AffineGroupHopf.Hom G H) (x : H.Coord) :
    φ.coordAlgHom x = φ x := rfl

/-- The coordinate map `O(H) → O(G)` of a morphism of affine groups, as a ring
homomorphism. -/
def coordRingHom (φ : AffineGroupHopf.Hom G H) : H.Coord →+* G.Coord :=
  (coordAlgHom φ).toRingHom

@[simp]
theorem coordRingHom_apply (φ : AffineGroupHopf.Hom G H) (x : H.Coord) :
    φ.coordRingHom x = φ x := rfl

/-- **`φ` is an fppf epimorphism**: its coordinate map is faithfully flat and of
finite presentation.

This is an actual property of the actual coordinate map of the actual morphism,
not a caller-chosen predicate: `RingHom.FaithfullyFlat` and
`RingHom.FinitePresentation` are Mathlib's properties of `φ♯ : O(H) → O(G)`.
Faithful flatness is the scheme-theoretic surjectivity (it implies surjectivity
on prime spectra), and finite presentation is the "fp" of "fppf". -/
def IsFppfSurjective (φ : AffineGroupHopf.Hom G H) : Prop :=
  φ.coordRingHom.FaithfullyFlat ∧ φ.coordRingHom.FinitePresentation

/-- **The identity morphism is an fppf epimorphism.** -/
theorem IsFppfSurjective.id (G : AffineGroupHopf.{u, v} R) :
    (AffineGroupHopf.Hom.id G).IsFppfSurjective :=
  ⟨RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id _⟩

/-- **A composite of fppf epimorphisms is an fppf epimorphism.** -/
theorem IsFppfSurjective.comp {ψ : AffineGroupHopf.Hom H K} {φ : AffineGroupHopf.Hom G H}
    (hψ : ψ.IsFppfSurjective) (hφ : φ.IsFppfSurjective) :
    (AffineGroupHopf.Hom.comp ψ φ).IsFppfSurjective := by
  have hcomp : (AffineGroupHopf.Hom.comp ψ φ).coordRingHom
      = φ.coordRingHom.comp ψ.coordRingHom := rfl
  rw [IsFppfSurjective, hcomp]
  exact ⟨RingHom.FaithfullyFlat.stableUnderComposition _ _ hψ.1 hφ.1,
    RingHom.finitePresentation_stableUnderComposition _ _ hψ.2 hφ.2⟩

/-- **An isomorphism of represented affine groups is an fppf epimorphism.**  A
bijective ring map is faithfully flat and of finite presentation. -/
theorem IsFppfSurjective.of_coord_bijective {φ : AffineGroupHopf.Hom G H}
    (h : Function.Bijective (φ : H.Coord → G.Coord)) : φ.IsFppfSurjective :=
  ⟨RingHom.FaithfullyFlat.of_bijective h, RingHom.FinitePresentation.of_bijective h⟩

/-- **The coordinate map of an fppf epimorphism is injective**: a faithfully
flat ring map is injective.  This is what rules out closed immersions with a
nonzero defining ideal, and is the engine of the negative witness below. -/
theorem IsFppfSurjective.coord_injective {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsFppfSurjective) : Function.Injective (φ : H.Coord → G.Coord) :=
  h.1.injective

end Hom

/-! ### Base change

The algebraic content is isolated first: for a tower `R → A → B` and a scalar
extension `R → S`, the square `A → B`, `S ⊗[R] A → S ⊗[R] B` is a pushout of
rings, so both halves of fppf surjectivity descend to it from Mathlib's
`IsStableUnderBaseChange` lemmas. -/

/-- The base change `S ⊗[R] A → S ⊗[R] B` of an `R`-algebra map `A → B`. -/
noncomputable def tensorBaseChangeMap (R₀ : Type*) (S A B : Type*) [CommRing R₀] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R₀ S] [Algebra R₀ A] [Algebra R₀ B] [Algebra A B]
    [IsScalarTower R₀ A B] : S ⊗[R₀] A →ₐ[R₀] S ⊗[R₀] B :=
  Algebra.TensorProduct.map (AlgHom.id R₀ S) (IsScalarTower.toAlgHom R₀ A B)

@[simp]
theorem tensorBaseChangeMap_tmul (R₀ : Type*) (S A B : Type*) [CommRing R₀] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R₀ S] [Algebra R₀ A] [Algebra R₀ B] [Algebra A B]
    [IsScalarTower R₀ A B] (s : S) (a : A) :
    tensorBaseChangeMap R₀ S A B (s ⊗ₜ[R₀] a) = s ⊗ₜ[R₀] (algebraMap A B a) := by
  simp [tensorBaseChangeMap]

/-- **Faithful flatness and finite presentation of a ring map are inherited by
its scalar extension.**  The two rings of the extension may live in a universe
different from that of the base `R₀`. -/
theorem tensorBaseChangeMap_faithfullyFlat_finitePresentation
    (R₀ : Type w) (S A B : Type v) [CommRing R₀] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R₀ S] [Algebra R₀ A] [Algebra R₀ B] [Algebra A B] [IsScalarTower R₀ A B]
    (hff : (algebraMap A B).FaithfullyFlat) (hfp : (algebraMap A B).FinitePresentation) :
    (tensorBaseChangeMap R₀ S A B).toRingHom.FaithfullyFlat ∧
      (tensorBaseChangeMap R₀ S A B).toRingHom.FinitePresentation := by
  letI : Algebra (S ⊗[R₀] A) (S ⊗[R₀] B) := (tensorBaseChangeMap R₀ S A B).toRingHom.toAlgebra
  letI : Algebra A (S ⊗[R₀] B) := ((algebraMap B (S ⊗[R₀] B)).comp (algebraMap A B)).toAlgebra
  have hmap : (algebraMap (S ⊗[R₀] A) (S ⊗[R₀] B))
      = (tensorBaseChangeMap R₀ S A B).toRingHom := rfl
  haveI ist1 : IsScalarTower A (S ⊗[R₀] A) (S ⊗[R₀] B) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := S ⊗[R₀] A) (A := S ⊗[R₀] B) fun a => by
      show algebraMap B (S ⊗[R₀] B) (algebraMap A B a)
          = (tensorBaseChangeMap R₀ S A B) (algebraMap A (S ⊗[R₀] A) a)
      show (1 : S) ⊗ₜ[R₀] (algebraMap A B a)
          = (tensorBaseChangeMap R₀ S A B) ((1 : S) ⊗ₜ[R₀] a)
      simp
  haveI ist2 : IsScalarTower A B (S ⊗[R₀] B) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := S ⊗[R₀] B) fun _ => rfl
  haveI ist3 : IsScalarTower R₀ A (S ⊗[R₀] B) :=
    IsScalarTower.of_algebraMap_eq (R := R₀) (S := A) (A := S ⊗[R₀] B) fun r => by
      show algebraMap R₀ (S ⊗[R₀] B) r
          = algebraMap B (S ⊗[R₀] B) (algebraMap A B (algebraMap R₀ A r))
      rw [← IsScalarTower.algebraMap_apply R₀ A B,
        ← IsScalarTower.algebraMap_apply R₀ B (S ⊗[R₀] B)]
  haveI ist4 : IsScalarTower S (S ⊗[R₀] A) (S ⊗[R₀] B) :=
    IsScalarTower.of_algebraMap_eq (R := S) (S := S ⊗[R₀] A) (A := S ⊗[R₀] B) fun s => by
      show algebraMap S (S ⊗[R₀] B) s
          = (tensorBaseChangeMap R₀ S A B) (algebraMap S (S ⊗[R₀] A) s)
      simp [Algebra.TensorProduct.algebraMap_apply]
  haveI ist5 : IsScalarTower R₀ (S ⊗[R₀] A) (S ⊗[R₀] B) :=
    IsScalarTower.of_algebraMap_eq (R := R₀) (S := S ⊗[R₀] A) (A := S ⊗[R₀] B) fun r => by
      rw [IsScalarTower.algebraMap_apply R₀ S (S ⊗[R₀] B),
        IsScalarTower.algebraMap_apply S (S ⊗[R₀] A) (S ⊗[R₀] B),
        ← IsScalarTower.algebraMap_apply R₀ S (S ⊗[R₀] A)]
  haveI hpush : Algebra.IsPushout A B (S ⊗[R₀] A) (S ⊗[R₀] B) := by
    rw [← Algebra.IsPushout.comp_iff (R := R₀) (S := A) (R' := S) (S' := S ⊗[R₀] A)
      (T := B) (T' := S ⊗[R₀] B)]
    infer_instance
  refine ⟨?_, ?_⟩
  · have := RingHom.FaithfullyFlat.isStableUnderBaseChange A B (S ⊗[R₀] A) (S ⊗[R₀] B) hff
    rwa [hmap] at this
  · have := RingHom.finitePresentation_isStableUnderBaseChange A B (S ⊗[R₀] A) (S ⊗[R₀] B) hfp
    rwa [hmap] at this

namespace Hom

variable {G H : AffineGroupHopf.{u, v} R}

/-- **fppf surjectivity is preserved by scalar extension.**

The scalar extension is taken in the universe of the coordinate algebras, which
is where the ring-map base-change API of Mathlib lives. -/
theorem IsFppfSurjective.baseChange {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsFppfSurjective) (S : Type v) [CommRing S] [Algebra R S] :
    (φ.baseChange S).IsFppfSurjective := by
  letI : Algebra H.Coord G.Coord := φ.coordRingHom.toAlgebra
  haveI : IsScalarTower R H.Coord G.Coord :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := H.Coord) (A := G.Coord)
      fun r => (φ.coordAlgHom.commutes r).symm
  have hcoord : (φ.baseChange S).coordRingHom
      = (tensorBaseChangeMap R S H.Coord G.Coord).toRingHom := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul s b =>
      show (φ.baseChange S) (s ⊗ₜ[R] b) = _
      rw [AffineGroupHopf.Hom.baseChange_tmul]
      show s ⊗ₜ[R] (φ b) = tensorBaseChangeMap R S H.Coord G.Coord (s ⊗ₜ[R] b)
      rw [tensorBaseChangeMap_tmul]
      rfl
    | add p q hp hq => rw [map_add, map_add, hp, hq]
  rw [IsFppfSurjective, hcoord]
  exact tensorBaseChangeMap_faithfullyFlat_finitePresentation R S H.Coord G.Coord h.1 h.2

end Hom

/-! ### Positive witness: the `n`-th power map of `𝔾ₘ`

The identity morphism is an fppf epimorphism for trivial reasons
(`Hom.IsFppfSurjective.id`).  The first genuinely nontrivial example is the
`n`-th power isogeny of the multiplicative group. -/

/-- **The `n`-th power morphism of `𝔾ₘ`**, induced by multiplication by `n` on
the character lattice `ℤ`.  On coordinates it is `T ↦ Tⁿ`. -/
noncomputable def powerMap (k : Type u) [CommRing k] (n : ℕ) :
    AffineGroupHopf.Hom (multiplicativeGroup k) (multiplicativeGroup k) :=
  AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.mulLeft (n : ℤ))

@[simp]
theorem powerMap_coordRingHom (k : Type u) [CommRing k] (n : ℕ) :
    (powerMap k n).coordRingHom = LaurentPowerMap.powerRingHom k n := rfl

theorem powerMap_T (k : Type u) [CommRing k] (n : ℕ) (m : ℤ) :
    powerMap k n (LaurentPolynomial.T m) = LaurentPolynomial.T ((n : ℤ) * m) :=
  LaurentPowerMap.powerRingHom_T n m

/-- **Positive witness.** The `n`-th power morphism of `𝔾ₘ` is an fppf
epimorphism for every `n > 0`, over every nontrivial base ring.

On coordinates it is the inclusion of the `n`-th power subring
`k[Tⁿ, T⁻ⁿ] ⊆ k[T, T⁻¹]`, which is free of rank `n`, hence faithfully flat, and
finitely presented since `k[T, T⁻¹] = k[Tⁿ, T⁻ⁿ][X] / (Xⁿ - Tⁿ)`. -/
theorem multiplicativeGroup_power_isFppfSurjective (k : Type u) [CommRing k] [Nontrivial k]
    (n : ℕ) (hn : n ≠ 0) : (powerMap k n).IsFppfSurjective :=
  LaurentPowerMap.powerRingHom_faithfullyFlat_finitePresentation k n hn

/-- **Positive witness, in the source-facing form**: the `n`-th power morphism of
`𝔾ₘ` is an fppf epimorphism whenever `n` is invertible in `k`.  (Invertibility is
used only to rule out `n = 0`; see
`multiplicativeGroup_power_isFppfSurjective` for the general statement.) -/
theorem multiplicativeGroup_power_isFppfSurjective_of_isUnit (k : Type u) [CommRing k]
    [Nontrivial k] (n : ℕ) (hn : IsUnit (n : k)) : (powerMap k n).IsFppfSurjective := by
  refine multiplicativeGroup_power_isFppfSurjective k n ?_
  rintro rfl
  simp at hn

/-! ### Negative witness: `μₙ ↪ 𝔾ₘ` is not an fppf epimorphism

A definition of "fppf epimorphism" that everything satisfies would be no better
than the caller-chosen predicate it replaces.  The inclusion of the group scheme
of `n`-th roots of unity into the multiplicative group is the standard closed
immersion which is emphatically *not* an fppf epimorphism, and the definition
above detects that: its coordinate map `k[T, T⁻¹] ↠ k[T, T⁻¹]/(Tⁿ - 1)` kills
the nonzero element `Tⁿ - 1`, while a faithfully flat ring map is injective. -/

/-- **The inclusion `μₙ ↪ 𝔾ₘ` is not an fppf epimorphism**, over any nontrivial
base ring.

The hypothesis `1 < n` is the source-facing one and is recorded here because it
is the case of interest; the proof does not use it, and the statement in fact
holds for every `n : ℕ+` (see `not_isFppfSurjective_mu_inclusion'`), since even
`μ₁ ↪ 𝔾ₘ` — the inclusion of the trivial subgroup — is a closed immersion with
nonzero defining ideal. -/
theorem not_isFppfSurjective_mu_inclusion' {k : Type u} [CommRing k] [Nontrivial k] (n : ℕ+) :
    ¬ ((mu k n).inclusion).IsFppfSurjective := by
  intro h
  have hmem : (LaurentPolynomial.T ((n : ℕ) : ℤ) - 1 : LaurentPolynomial k)
      ∈ (mu k n).ideal.toIdeal := by
    simpa using!
      Ideal.mem_span_singleton_self (LaurentPolynomial.T ((n : ℕ) : ℤ) - 1 : LaurentPolynomial k)
  have hzero : ((mu k n).inclusion) (LaurentPolynomial.T ((n : ℕ) : ℤ) - 1 : LaurentPolynomial k)
      = ((mu k n).inclusion) (0 : LaurentPolynomial k) := by
    rw [ClosedSubgroup.inclusion_apply, ClosedSubgroup.inclusion_apply,
      (mu k n).ideal.mkAlgHom_eq_zero hmem, map_zero]
  have hcancel := h.coord_injective hzero
  have hone : (LaurentPolynomial.T ((n : ℕ) : ℤ) : LaurentPolynomial k) = 1 := by
    rwa [sub_eq_zero] at hcancel
  have hT0 : (LaurentPolynomial.T (0 : ℤ) : LaurentPolynomial k) = 1 := rfl
  rw [← hT0] at hone
  have := (Finsupp.single_eq_single_iff ((n : ℕ) : ℤ) 0 (1 : k) (1 : k)).1 hone
  simp at this

/-- **The inclusion `μₙ ↪ 𝔾ₘ` is not an fppf epimorphism**, in the source-facing
form with `1 < n`. -/
theorem not_isFppfSurjective_mu_inclusion {k : Type u} [CommRing k] [Nontrivial k]
    (n : ℕ+) (hn : 1 < n) : ¬ ((mu k n).inclusion).IsFppfSurjective := by
  have _hn : 1 < n := hn
  exact not_isFppfSurjective_mu_inclusion' n

end Fppf

end AffineGroupHopf

end VasiuICM
