import Mathlib

/-!
# Dual numbers over an affine base, as actual schemes over `Spec R`

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal of `A` is the dual of the
  Lie algebra of the universal vector extension `E(A)`.  Since `E(A)` is a
  positive-dimensional *non-affine* group scheme in general (the universal
  vector extension of an abelian scheme is anti-affine in characteristic zero),
  the `Lie` used there must be intrinsic — defined at the identity section, not
  from global sections of the structure sheaf.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I: `Lie(G)` is the module of invariant derivations, equivalently the
  `S`-points of `G` over the dual numbers reducing to the identity.

This file supplies the *base* infrastructure for the intrinsic construction of
`RequestProject/Crystalline/LieTangent.lean`: the ring of dual numbers
`R[ε] = R ⊕ Rε` (`ε² = 0`), the ring `R[ε₁, ε₂]` of *two* dual numbers with
`(ε₁, ε₂)² = 0`, and the actual scheme morphisms over `Spec R` between their
spectra which implement

```text
ε ↦ 0          (the zero section, i.e. reduction R[ε] → R)
ε ↦ r ε        (the scalar action of r ∈ R on tangent vectors)
ε ↦ ε₁ + ε₂    (the "co-addition" used to prove additivity in the scalar)
ε ↦ ε₁, ε ↦ ε₂ (the two axes)
ε₁ ↦ r ε, ε₂ ↦ s ε
```

Everything is built from Mathlib's `TrivSqZeroExt R M` (`R ⊕ M` with `M`
square zero): `R[ε] = TrivSqZeroExt R R` and
`R[ε₁, ε₂] = TrivSqZeroExt R (R × R)`, and every morphism below is
`TrivSqZeroExt.map` of an actual `R`-linear map, so the identities between
them are identities of linear maps.

No affineness hypothesis on any group scheme occurs anywhere in this file: the
dual-number schemes are the *source* of the tangent vectors, and the target may
be an arbitrary scheme.

## Main declarations

* `Va3.Lie.dnum R`, `Va3.Lie.dnum2 R` — the rings `R[ε]` and `R[ε₁, ε₂]`.
* `Va3.Lie.dPt R`, `Va3.Lie.dPt2 R` — their spectra as objects of
  `Over (Spec R)`.
* `Va3.Lie.zeroSec R` — the zero section `Spec R ⟶ Spec R[ε]` (`ε ↦ 0`).
* `Va3.Lie.tScale R r`, `Va3.Lie.tDiag R`, `Va3.Lie.tInjLeft R`,
  `Va3.Lie.tInjRight R`, `Va3.Lie.tComb R r s` — the structural morphisms, and
  the composition identities relating them.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits TrivSqZeroExt MonoidalCategory
open CartesianMonoidalCategory

noncomputable section

namespace Va3
namespace Lie

variable (R : CommRingCat.{u})

/-! ## 1. The two dual-number rings -/

/-- **The dual numbers `R[ε] = R ⊕ Rε`, `ε² = 0`**, as an actual object of
`CommRingCat`.  Tangent vectors at the identity of a group scheme over
`Spec R` are `R[ε]`-points reducing to the identity (Messing, LNM 264,
Ch. I). -/
abbrev dnum : CommRingCat.{u} := CommRingCat.of (TrivSqZeroExt R R)

/-- **The ring `R[ε₁, ε₂] = R ⊕ Rε₁ ⊕ Rε₂` with `(ε₁, ε₂)² = 0`.**

This is the ring over which the additivity of the scalar action of `R` on
tangent vectors is expressed: it carries the two "axes" `ε ↦ ε₁`, `ε ↦ ε₂` and
the "co-addition" `ε ↦ ε₁ + ε₂`. -/
abbrev dnum2 : CommRingCat.{u} := CommRingCat.of (TrivSqZeroExt R (R × R))

/-- The structural inclusion `R → R[ε]`. -/
def dInl : R ⟶ dnum R := CommRingCat.ofHom (TrivSqZeroExt.inlAlgHom R R R).toRingHom

/-- The structural inclusion `R → R[ε₁, ε₂]`. -/
def dInl2 : R ⟶ dnum2 R :=
  CommRingCat.ofHom (TrivSqZeroExt.inlAlgHom R R (R × R)).toRingHom

/-- The reduction `R[ε] → R`, `ε ↦ 0`. -/
def dFst : dnum R ⟶ R := CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom

@[simp] lemma dInl_dFst : dInl R ≫ dFst R = 𝟙 R := by
  ext x
  simp [dInl, dFst]

/-- Reduction from the dual numbers is surjective: every scalar is the
reduction of the corresponding constant dual number. -/
lemma dFst_surjective : Function.Surjective (dFst R).hom := by
  intro r
  exact ⟨TrivSqZeroExt.inl r, by simp [dFst]⟩

/-- The kernel of reduction from the dual numbers consists of square-zero
elements, hence is contained in the nilradical. -/
lemma dFst_ker_le_nilradical : RingHom.ker (dFst R).hom ≤ nilradical (dnum R) := by
  intro x hx
  rw [mem_nilradical]
  refine ⟨2, ?_⟩
  have hfst : x.fst = 0 := hx
  ext <;> simp [pow_two, hfst]

/-- More precisely, the reduction ideal of the dual numbers is square zero.
This is the nilpotent ideal to which formal smoothness is applied in the
dual-number lifting argument. -/
lemma dFst_ker_sq : RingHom.ker (dFst R).hom ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hxfst : x.fst = 0 := hx
  have hyfst : y.fst = 0 := hy
  ext <;> simp [hxfst, hyfst]

/-- The reduction ideal is nilpotent, in the ideal-theoretic form consumed by
the formal-smooth lifting theorem. -/
lemma dFst_ker_isNilpotent : IsNilpotent (RingHom.ker (dFst R).hom) :=
  ⟨2, dFst_ker_sq R⟩

/-! ### Ring maps induced by `R`-linear maps -/

/-- The `R`-algebra endomorphism of `R[ε]` induced by an `R`-linear map
`R → R`. -/
def dmap11 (f : R →ₗ[R] R) : dnum R ⟶ dnum R :=
  CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom

/-- The `R`-algebra map `R[ε] → R[ε₁, ε₂]` induced by an `R`-linear map
`R → R × R`. -/
def dmap12 (f : R →ₗ[R] (R × R)) : dnum R ⟶ dnum2 R :=
  CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom

/-- The `R`-algebra map `R[ε₁, ε₂] → R[ε]` induced by an `R`-linear map
`R × R → R`. -/
def dmap21 (f : (R × R) →ₗ[R] R) : dnum2 R ⟶ dnum R :=
  CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom

/-- The `R`-algebra endomorphism of `R[ε₁, ε₂]` induced by an `R`-linear map
`R × R → R × R`. -/
def dmap22 (f : (R × R) →ₗ[R] (R × R)) : dnum2 R ⟶ dnum2 R :=
  CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom

lemma dmap12_dmap21 (f : R →ₗ[R] (R × R)) (g : (R × R) →ₗ[R] R) :
    dmap12 R f ≫ dmap21 R g = dmap11 R (g ∘ₗ f) := by
  rw [dmap12, dmap21, dmap11, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_map f g).symm)

lemma dmap11_dmap12 (f : R →ₗ[R] R) (g : R →ₗ[R] (R × R)) :
    dmap11 R f ≫ dmap12 R g = dmap12 R (g ∘ₗ f) := by
  rw [dmap11, dmap12, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_map f g).symm)

lemma dmap12_dmap22 (f : R →ₗ[R] (R × R)) (g : (R × R) →ₗ[R] (R × R)) :
    dmap12 R f ≫ dmap22 R g = dmap12 R (g ∘ₗ f) := by
  rw [dmap12, dmap22, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_map f g).symm)

lemma dmap11_dmap11 (f g : R →ₗ[R] R) :
    dmap11 R f ≫ dmap11 R g = dmap11 R (g ∘ₗ f) := by
  rw [dmap11, dmap11, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_map f g).symm)

@[simp] lemma dmap11_id : dmap11 R LinearMap.id = 𝟙 (dnum R) := by
  rw [dmap11, TrivSqZeroExt.map_id]; rfl

@[simp] lemma dInl_dmap11 (f : R →ₗ[R] R) : dInl R ≫ dmap11 R f = dInl R := by
  rw [dInl, dmap11, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_inlAlgHom f))

@[simp] lemma dInl_dmap12 (f : R →ₗ[R] (R × R)) : dInl R ≫ dmap12 R f = dInl2 R := by
  rw [dInl, dmap12, dInl2, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_inlAlgHom f))

@[simp] lemma dInl2_dmap21 (f : (R × R) →ₗ[R] R) : dInl2 R ≫ dmap21 R f = dInl R := by
  rw [dInl, dmap21, dInl2, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_inlAlgHom f))

@[simp] lemma dInl2_dmap22 (f : (R × R) →ₗ[R] (R × R)) :
    dInl2 R ≫ dmap22 R f = dInl2 R := by
  rw [dmap22, dInl2, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_inlAlgHom f))

@[simp] lemma dmap11_dFst (f : R →ₗ[R] R) : dmap11 R f ≫ dFst R = dFst R := by
  rw [dmap11, dFst, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom
    (congrArg AlgHom.toRingHom (TrivSqZeroExt.fstHom_comp_map f))

/-! ## 2. The structural `R`-linear maps -/

/-- `x ↦ r x`, the linear map inducing the scalar action on tangent vectors. -/
def lScale (r : R) : R →ₗ[R] R := r • LinearMap.id

/-- `(a, b) ↦ (r a, r b)`, the two-variable version of `lScale`. -/
def lScale2 (r : R) : (R × R) →ₗ[R] (R × R) := r • LinearMap.id

/-- `x ↦ (x, x)`, inducing the co-addition `ε ↦ ε₁ + ε₂`. -/
def lDiag : R →ₗ[R] (R × R) := LinearMap.prod LinearMap.id LinearMap.id

/-- `(a, b) ↦ r a + s b`, inducing `ε₁ ↦ r ε`, `ε₂ ↦ s ε`. -/
def lComb (r s : R) : (R × R) →ₗ[R] R :=
  r • LinearMap.fst R R R + s • LinearMap.snd R R R

@[simp] lemma lComb_lDiag (r s : R) : lComb R r s ∘ₗ lDiag R = lScale R (r + s) := by
  ext; simp [lComb, lDiag, lScale]

@[simp] lemma lComb_inl (r s : R) :
    lComb R r s ∘ₗ (LinearMap.inl R R R) = lScale R r := by
  ext; simp [lComb, lScale]

@[simp] lemma lComb_inr (r s : R) :
    lComb R r s ∘ₗ (LinearMap.inr R R R) = lScale R s := by
  ext; simp [lComb, lScale]

@[simp] lemma lDiag_lScale (r : R) :
    lDiag R ∘ₗ lScale R r = lScale2 R r ∘ₗ lDiag R := by
  ext <;> simp [lDiag, lScale, lScale2]

@[simp] lemma inl_lScale (r : R) :
    (LinearMap.inl R R R) ∘ₗ lScale R r = lScale2 R r ∘ₗ (LinearMap.inl R R R) := by
  ext <;> simp [lScale, lScale2]

@[simp] lemma inr_lScale (r : R) :
    (LinearMap.inr R R R) ∘ₗ lScale R r = lScale2 R r ∘ₗ (LinearMap.inr R R R) := by
  ext <;> simp [lScale, lScale2]

@[simp] lemma lScale_lScale (r s : R) :
    lScale R r ∘ₗ lScale R s = lScale R (r * s) := by
  ext; simp [lScale]

@[simp] lemma lScale_one : lScale R 1 = LinearMap.id := by ext; simp [lScale]

@[simp] lemma lScale_zero : lScale R 0 = 0 := by ext; simp [lScale]

/-! ## 3. The dual-number schemes over `Spec R` -/

/-- **`Spec R[ε]` as an actual scheme over `Spec R`.**  A tangent vector of a
group scheme `G` over `Spec R` is a morphism `dPt R ⟶ G` in `Over (Spec R)`
reducing to the identity along `zeroSec`. -/
def dPt : Over (Spec R) := Over.mk (Spec.map (dInl R))

/-- **`Spec R[ε₁, ε₂]` as an actual scheme over `Spec R`.** -/
def dPt2 : Over (Spec R) := Over.mk (Spec.map (dInl2 R))

@[simp] lemma dPt_hom : (dPt R).hom = Spec.map (dInl R) := rfl
@[simp] lemma dPt2_hom : (dPt2 R).hom = Spec.map (dInl2 R) := rfl

/-- The zero section `Spec R ⟶ Spec R[ε]` (`ε ↦ 0`), as a morphism from the
unit object of `Over (Spec R)`.  Reduction along it is what pins a tangent
vector to the identity section. -/
def zeroSec : (𝟙_ (Over (Spec R))) ⟶ dPt R :=
  Over.homMk (Spec.map (dFst R)) (by
    show Spec.map (dFst R) ≫ Spec.map (dInl R) = 𝟙 (Spec R)
    rw [← Spec.map_comp, dInl_dFst, Spec.map_id])

@[simp] lemma zeroSec_left : (zeroSec R).left = Spec.map (dFst R) := rfl

/-- **A square-zero thickening does not change the underlying topological
space.**  The zero section `Spec R ⟶ Spec R[ε]` is a homeomorphism on
underlying spaces.  This is the globalization input for infinitesimal lifting:
an open neighbourhood of the reduced subscheme already contains every point
of the dual-number scheme. -/
theorem zeroSec_isHomeomorph : IsHomeomorph (zeroSec R).left.base := by
  change IsHomeomorph (PrimeSpectrum.comap (dFst R).hom)
  apply PrimeSpectrum.isHomeomorph_comap
  · intro r
    obtain ⟨x, rfl⟩ := dFst_surjective R r
    exact ⟨1, zero_lt_one, x, by simp⟩
  · exact dFst_ker_le_nilradical R

/-- A subset of `Spec R[ε]` is the whole space as soon as its inverse image
along the reduced zero section is the whole of `Spec R`.  Applied to an open
lifting locus, this turns a lift constructed near every reduced point into a
global lift over the dual numbers. -/
theorem zeroSec_preimage_eq_univ_iff (s : Set (Spec (dnum R))) :
    (zeroSec R).left.base ⁻¹' s = Set.univ ↔ s = Set.univ := by
  rw [Set.preimage_eq_univ_iff,
    Set.range_eq_univ.mpr (zeroSec_isHomeomorph R).surjective]
  simp

/-- The morphism `Spec R[ε] ⟶ Spec R[ε]` given by `ε ↦ r ε`; precomposition
with it is the scalar action of `r` on tangent vectors. -/
def tScale (r : R) : dPt R ⟶ dPt R :=
  Over.homMk (Spec.map (dmap11 R (lScale R r))) (by
    show Spec.map (dmap11 R (lScale R r)) ≫ Spec.map (dInl R) = Spec.map (dInl R)
    rw [← Spec.map_comp, dInl_dmap11])

/-- The morphism `Spec R[ε₁, ε₂] ⟶ Spec R[ε₁, ε₂]` given by `ε_i ↦ r ε_i`. -/
def tScale2 (r : R) : dPt2 R ⟶ dPt2 R :=
  Over.homMk (Spec.map (dmap22 R (lScale2 R r))) (by
    show Spec.map (dmap22 R (lScale2 R r)) ≫ Spec.map (dInl2 R) = Spec.map (dInl2 R)
    rw [← Spec.map_comp, dInl2_dmap22])

/-- The morphism `Spec R[ε₁, ε₂] ⟶ Spec R[ε]` dual to the co-addition
`ε ↦ ε₁ + ε₂`. -/
def tDiag : dPt2 R ⟶ dPt R :=
  Over.homMk (Spec.map (dmap12 R (lDiag R))) (by
    show Spec.map (dmap12 R (lDiag R)) ≫ Spec.map (dInl R) = Spec.map (dInl2 R)
    rw [← Spec.map_comp, dInl_dmap12])

/-- The first axis `ε ↦ ε₁`. -/
def tInjLeft : dPt2 R ⟶ dPt R :=
  Over.homMk (Spec.map (dmap12 R (LinearMap.inl R R R))) (by
    show Spec.map (dmap12 R (LinearMap.inl R R R)) ≫ Spec.map (dInl R) = Spec.map (dInl2 R)
    rw [← Spec.map_comp, dInl_dmap12])

/-- The second axis `ε ↦ ε₂`. -/
def tInjRight : dPt2 R ⟶ dPt R :=
  Over.homMk (Spec.map (dmap12 R (LinearMap.inr R R R))) (by
    show Spec.map (dmap12 R (LinearMap.inr R R R)) ≫ Spec.map (dInl R) = Spec.map (dInl2 R)
    rw [← Spec.map_comp, dInl_dmap12])

/-- The morphism `Spec R[ε] ⟶ Spec R[ε₁, ε₂]` dual to `ε₁ ↦ r ε`,
`ε₂ ↦ s ε`. -/
def tComb (r s : R) : dPt R ⟶ dPt2 R :=
  Over.homMk (Spec.map (dmap21 R (lComb R r s))) (by
    show Spec.map (dmap21 R (lComb R r s)) ≫ Spec.map (dInl2 R) = Spec.map (dInl R)
    rw [← Spec.map_comp, dInl2_dmap21])

@[simp] lemma tScale_left (r : R) : (tScale R r).left = Spec.map (dmap11 R (lScale R r)) := rfl
@[simp] lemma tScale2_left (r : R) :
    (tScale2 R r).left = Spec.map (dmap22 R (lScale2 R r)) := rfl
@[simp] lemma tDiag_left : (tDiag R).left = Spec.map (dmap12 R (lDiag R)) := rfl
@[simp] lemma tInjLeft_left :
    (tInjLeft R).left = Spec.map (dmap12 R (LinearMap.inl R R R)) := rfl
@[simp] lemma tInjRight_left :
    (tInjRight R).left = Spec.map (dmap12 R (LinearMap.inr R R R)) := rfl
@[simp] lemma tComb_left (r s : R) :
    (tComb R r s).left = Spec.map (dmap21 R (lComb R r s)) := rfl

/-- Projection from the two-direction dual numbers to the first axis is
surjective on coordinate rings. -/
lemma dmap21_leftAxis_surjective :
    Function.Surjective (dmap21 R (lComb R 1 0)).hom := by
  rintro ⟨r, x⟩
  refine ⟨⟨r, (x, 0)⟩, ?_⟩
  ext <;> simp [dmap21, lComb]

/-- The kernel of projection to the first dual-number axis consists of
square-zero elements. -/
lemma dmap21_leftAxis_ker_le_nilradical :
    RingHom.ker (dmap21 R (lComb R 1 0)).hom ≤ nilradical (dnum2 R) := by
  intro x hx
  rw [mem_nilradical]
  refine ⟨2, ?_⟩
  have hfst : x.fst = 0 := by
    have := congrArg TrivSqZeroExt.fst hx
    simpa [dmap21, lComb] using! this
  ext <;> simp [pow_two, hfst]

/-- The first-axis inclusion
`Spec R[ε] → Spec R[ε₁,ε₂]` is a homeomorphism on underlying
spaces: both square-zero thickenings have the same prime spectrum as `R`. -/
theorem tComb_leftAxis_isHomeomorph :
    IsHomeomorph (tComb R 1 0).left.base := by
  change IsHomeomorph
    (PrimeSpectrum.comap (dmap21 R (lComb R 1 0)).hom)
  apply PrimeSpectrum.isHomeomorph_comap
  · intro x
    obtain ⟨y, rfl⟩ := dmap21_leftAxis_surjective R x
    exact ⟨1, zero_lt_one, y, by simp⟩
  · exact dmap21_leftAxis_ker_le_nilradical R

/-! ## 4. The composition identities

These are the identities of linear maps of §2, transported through
`TrivSqZeroExt.map` and `Spec`.  They are exactly the relations the module
axioms for the tangent space reduce to. -/

/-- `ε ↦ (r + s) ε` factors as `ε₁ ↦ rε, ε₂ ↦ sε` after `ε ↦ ε₁ + ε₂`.  This is
the geometric source of `(r + s) • v = r • v + s • v`. -/
@[simp] lemma tComb_tDiag (r s : R) : tComb R r s ≫ tDiag R = tScale R (r + s) := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap21 R (lComb R r s)) ≫ Spec.map (dmap12 R (lDiag R))
      = Spec.map (dmap11 R (lScale R (r + s)))
  rw [← Spec.map_comp, dmap12_dmap21, lComb_lDiag]

@[simp] lemma tComb_tInjLeft (r s : R) : tComb R r s ≫ tInjLeft R = tScale R r := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap21 R (lComb R r s)) ≫ Spec.map (dmap12 R (LinearMap.inl R R R))
      = Spec.map (dmap11 R (lScale R r))
  rw [← Spec.map_comp, dmap12_dmap21, lComb_inl]

@[simp] lemma tComb_tInjRight (r s : R) : tComb R r s ≫ tInjRight R = tScale R s := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap21 R (lComb R r s)) ≫ Spec.map (dmap12 R (LinearMap.inr R R R))
      = Spec.map (dmap11 R (lScale R s))
  rw [← Spec.map_comp, dmap12_dmap21, lComb_inr]

@[simp] lemma tScale_tDiag (r : R) : tScale2 R r ≫ tDiag R = tDiag R ≫ tScale R r := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap22 R (lScale2 R r)) ≫ Spec.map (dmap12 R (lDiag R))
      = Spec.map (dmap12 R (lDiag R)) ≫ Spec.map (dmap11 R (lScale R r))
  rw [← Spec.map_comp, ← Spec.map_comp, dmap12_dmap22, dmap11_dmap12, lDiag_lScale]

@[simp] lemma tScale_tInjLeft (r : R) :
    tScale2 R r ≫ tInjLeft R = tInjLeft R ≫ tScale R r := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap22 R (lScale2 R r)) ≫ Spec.map (dmap12 R (LinearMap.inl R R R))
      = Spec.map (dmap12 R (LinearMap.inl R R R)) ≫ Spec.map (dmap11 R (lScale R r))
  rw [← Spec.map_comp, ← Spec.map_comp, dmap12_dmap22, dmap11_dmap12, inl_lScale]

@[simp] lemma tScale_tInjRight (r : R) :
    tScale2 R r ≫ tInjRight R = tInjRight R ≫ tScale R r := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap22 R (lScale2 R r)) ≫ Spec.map (dmap12 R (LinearMap.inr R R R))
      = Spec.map (dmap12 R (LinearMap.inr R R R)) ≫ Spec.map (dmap11 R (lScale R r))
  rw [← Spec.map_comp, ← Spec.map_comp, dmap12_dmap22, dmap11_dmap12, inr_lScale]

@[simp] lemma tScale_tScale (r s : R) :
    tScale R r ≫ tScale R s = tScale R (r * s) := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap11 R (lScale R r)) ≫ Spec.map (dmap11 R (lScale R s))
      = Spec.map (dmap11 R (lScale R (r * s)))
  rw [← Spec.map_comp, dmap11_dmap11, lScale_lScale, mul_comm]

@[simp] lemma tScale_one : tScale R 1 = 𝟙 (dPt R) := by
  apply Over.OverMorphism.ext
  show Spec.map (dmap11 R (lScale R 1)) = 𝟙 (Spec (dnum R))
  rw [lScale_one, dmap11_id, Spec.map_id]

@[simp] lemma zeroSec_tScale (r : R) : zeroSec R ≫ tScale R r = zeroSec R := by
  apply Over.OverMorphism.ext
  show Spec.map (dFst R) ≫ Spec.map (dmap11 R (lScale R r)) = Spec.map (dFst R)
  rw [← Spec.map_comp, dmap11_dFst]

/-- The left component of the unique morphism to the unit object of
`Over (Spec R)` is the structure morphism. -/
lemma toUnit_left (X : Over (Spec R)) : (toUnit X).left = X.hom := by
  simp

/-- `ε ↦ 0 ε` is the composite `Spec R[ε] → Spec R → Spec R[ε]`; this is the
geometric source of `0 • v = 0`. -/
lemma tScale_zero : tScale R 0 = toUnit (dPt R) ≫ zeroSec R := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, toUnit_left, zeroSec_left, dPt_hom, tScale_left]
  rw [← Spec.map_comp]
  congr 1
  rw [lScale_zero, dmap11]
  ext x
  -- Mathlib v4.31: `ext` on dual numbers also produces the `ε` components.
  all_goals simp [dInl, dFst, TrivSqZeroExt.algebraMap_eq_inl]

end Lie
end Va3
