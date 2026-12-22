import RequestProject.Concrete.AlternatingPairing
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-!
# Perfect alternating forms — a source-faithful global definition

This module implements the **first architecture-inversion cluster**: the notion
of a *perfect alternating form* is moved out of the caller-selected blueprint
signature `VasiuICM.HodgeCoverTheory` and given here as an ordinary global
mathematical definition, grounded in Mathlib.

## Source

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*
(arXiv `math/0307098`), §2.1 (*Notations and conventions*):

> For every free module `M` of finite rank over a commutative ring `R` we
> denote by `M*` its dual. […] A bilinear form on `M` is called **perfect** if
> it induces an isomorphism from `M` into its dual `M*`. […] A pair `(M,ψ)`
> with `M` as above and with `ψ` a perfect alternating form on it, is called a
> **symplectic space** over `R`.

`VasiuICM.IsPerfectAlternating` below is that definition: alternating, plus
bijectivity of the induced map into the dual.  For a linear map of `R`-modules,
bijectivity is exactly being an isomorphism, so the transcription is exact.
The source additionally assumes `M` free of finite rank; the definition below
does not require that, so it agrees with the source wherever the source
applies.  See `SEMANTIC_DEFINITION_SOURCE_FIDELITY.md`, notion 1
(`EXACT_MATCH`).

## Dependency direction

```text
Mathlib → RequestProject.Concrete.* → Conditional adapter → Moonen blueprint
```

Nothing here imports a blueprint signature, and no blueprint vocabulary flows
into this file.

## Contents

* the definition, and its two projections;
* a **positive** example — the standard rank-two symplectic form over `ℤ`;
* a **negative** example — its double, which is alternating but not perfect;
* the **stability theorem needed by the blueprint**: a direct sum of perfect
  alternating forms is a perfect alternating form (used by the Vasiu §6.5.1
  product construction, where it replaces a formerly assumed interface field).
-/

namespace VasiuICM

variable {R M N : Type*}

/-- **Vasiu `math/0307098` §2.1.**  A bilinear form is *perfect alternating*
(equivalently: `(M, b)` is a symplectic space) when it is alternating and the
induced map `M → M*` into the linear dual is an isomorphism. -/
def IsPerfectAlternating [CommRing R] [AddCommGroup M] [Module R M]
    (b : LinearMap.BilinForm R M) : Prop :=
  (∀ x, b x x = 0) ∧ Function.Bijective (alternatingPairingMap b)

section Projections

variable [CommRing R] [AddCommGroup M] [Module R M] {b : LinearMap.BilinForm R M}

/-- A perfect alternating form is alternating. -/
theorem IsPerfectAlternating.isAlt (h : IsPerfectAlternating b) (x : M) : b x x = 0 := h.1 x

/-- A perfect alternating form is perfect, i.e. unimodular. -/
theorem IsPerfectAlternating.perfect (h : IsPerfectAlternating b) :
    Function.Bijective (alternatingPairingMap b) := h.2

/-- A perfect alternating form is antisymmetric. -/
theorem IsPerfectAlternating.neg_swap (h : IsPerfectAlternating b) (x y : M) :
    b x y = - b y x := by
  have hxy := h.1 (x + y)
  have hx := h.1 x
  have hy := h.1 y
  simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero] at hxy
  linear_combination hxy

end Projections

/-! ## The standard rank-two symplectic space over an arbitrary base

Vasiu §2.1 speaks of a symplectic space over any commutative ring, and the
§5.8.3 target `(W, ψ)` is a symplectic space over `ℚ`.  The standard rank-two
form is therefore developed over an arbitrary commutative ring `R`; the two
special cases used elsewhere are `R = ℤ` (integral examples) and `R = ℚ` (the
rational target of §5.8.3). -/

section Standard

variable (R : Type*) [CommRing R]

/-- The standard alternating form `x₀y₁ − x₁y₀` on `R²`. -/
def standardSymplecticOn : LinearMap.BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

@[simp] theorem standardSymplecticOn_apply (x y : Fin 2 → R) :
    standardSymplecticOn R x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- Every vector of `R²` is the coordinate combination of `![1,0]` and `![0,1]`. -/
theorem pi_fin2_eq_on (y : Fin 2 → R) : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by
  funext i
  fin_cases i <;> simp

/-- A linear functional on `R²` is determined by its values on the two standard
basis vectors. -/
theorem dual_apply_eq_on (f : Module.Dual R (Fin 2 → R)) (y : Fin 2 → R) :
    f y = y 0 * f ![1, 0] + y 1 * f ![0, 1] := by
  conv_lhs => rw [pi_fin2_eq_on R y]
  rw [map_add, map_smul, map_smul]
  simp

/-- **The standard rank-two symplectic space over any commutative ring.**  The
form `x₀y₁ − x₁y₀` on `R²` is perfect alternating, i.e. `(R², ψ)` is a
symplectic space in the sense of Vasiu §2.1. -/
theorem standardSymplecticOn_isPerfectAlternating :
    IsPerfectAlternating (standardSymplecticOn R) := by
  refine ⟨fun x => by simp [mul_comm], ⟨?_, ?_⟩⟩
  · intro x y hxy
    have h0 : standardSymplecticOn R x ![0, 1] = standardSymplecticOn R y ![0, 1] := by
      have := congrArg (fun g => g ![0, 1]) hxy
      simpa using! this
    have h1 : standardSymplecticOn R x ![1, 0] = standardSymplecticOn R y ![1, 0] := by
      have := congrArg (fun g => g ![1, 0]) hxy
      simpa using! this
    funext i
    fin_cases i
    · simpa using! h0
    · have : -x 1 = -y 1 := by simpa using! h1
      simpa using! neg_injective this
  · intro f
    refine ⟨![f ![0, 1], -f ![1, 0]], LinearMap.ext fun y => ?_⟩
    rw [alternatingPairingMap_apply, standardSymplecticOn_apply, dual_apply_eq_on R f y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end Standard

/-! ## Positive and negative examples over `ℤ` -/

/-- The standard alternating form `x₀y₁ − x₁y₀` on `ℤ²`. -/
def standardSymplectic : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := standardSymplecticOn ℤ

@[simp] theorem standardSymplectic_apply (x y : Fin 2 → ℤ) :
    standardSymplectic x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- Every vector of `ℤ²` is the coordinate combination of `![1,0]` and `![0,1]`. -/
theorem pi_fin2_eq (y : Fin 2 → ℤ) : y = y 0 • ![1, 0] + y 1 • ![0, 1] :=
  pi_fin2_eq_on ℤ y

/-- A linear functional on `ℤ²` is determined by its values on the two standard
basis vectors. -/
theorem dual_apply_eq (f : Module.Dual ℤ (Fin 2 → ℤ)) (y : Fin 2 → ℤ) :
    f y = y 0 * f ![1, 0] + y 1 * f ![0, 1] :=
  dual_apply_eq_on ℤ f y

/-- **Positive example.**  The standard rank-two symplectic form over `ℤ` is a
perfect alternating form, i.e. `(ℤ², standardSymplectic)` is a symplectic space
in the sense of Vasiu §2.1. -/
theorem standardSymplectic_isPerfectAlternating :
    IsPerfectAlternating standardSymplectic :=
  standardSymplecticOn_isPerfectAlternating ℤ

/-- The doubled symplectic form on `ℤ²`. -/
def doubledSymplectic : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  (2 : ℤ) • standardSymplectic

@[simp] theorem doubledSymplectic_apply (x y : Fin 2 → ℤ) :
    doubledSymplectic x y = 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [doubledSymplectic, mul_comm]

/-- **Negative example.**  The doubled symplectic form is alternating but *not*
perfect over `ℤ`: the first coordinate functional is not in the image of its
pairing map, because every value of that pairing map is even.  So
`IsPerfectAlternating` is not constantly true. -/
theorem doubledSymplectic_not_isPerfectAlternating :
    ¬ IsPerfectAlternating doubledSymplectic := by
  rintro ⟨-, -, hsurj⟩
  obtain ⟨x, hx⟩ := hsurj (LinearMap.proj 0)
  have h : doubledSymplectic x ![1, 0]
      = (LinearMap.proj 0 : Module.Dual ℤ (Fin 2 → ℤ)) ![1, 0] :=
    congrArg (fun g => g ![1, 0]) hx
  rw [doubledSymplectic_apply] at h
  simp at h
  omega

/-! ## Degenerate alternating forms are not perfect

Alternation alone is far weaker than Vasiu §2.1's requirement.  The zero form
is alternating on every module, and it is perfect only on the zero module. -/

/-- A perfect alternating form is nondegenerate: a vector pairing to zero with
everything is zero.  (This is the injectivity half of perfectness, spelled
out.) -/
theorem IsPerfectAlternating.eq_zero_of_forall_eq_zero [CommRing R] [AddCommGroup M]
    [Module R M] {b : LinearMap.BilinForm R M} (hb : IsPerfectAlternating b) {x : M}
    (hx : ∀ y, b x y = 0) : x = 0 := by
  refine hb.2.1 (LinearMap.ext fun y => ?_)
  simpa using! hx y

/-- **Negative example / regression.**  The zero form on a nonzero module is
alternating but *not* perfect alternating: perfectness forces the module to
vanish.  So a structure that only requires `∀ x, ψ x x = 0` is strictly weaker
than Vasiu §2.1's symplectic space. -/
theorem not_isPerfectAlternating_zero [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial M] : ¬ IsPerfectAlternating (0 : LinearMap.BilinForm R M) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx (h.eq_zero_of_forall_eq_zero (x := x) fun y => rfl)

/-- The zero form is alternating on every module, so the two conditions really
are different. -/
theorem isAlt_zero [CommRing R] [AddCommGroup M] [Module R M] (x : M) :
    (0 : LinearMap.BilinForm R M) x x = 0 := rfl

/-! ## Stability under direct sums

This is the property the Vasiu §6.5.1 product construction needs.  It used to
be an assumed field of the product interface (`perfectAlternating_prod`); it is
now a theorem about the global definition. -/

/-- The direct sum of two bilinear forms. -/
def directSumAlternatingForm [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (b : LinearMap.BilinForm R M) (c : LinearMap.BilinForm R N) :
    LinearMap.BilinForm R (M × N) :=
  LinearMap.mk₂ R (fun x y => b x.1 y.1 + c x.2 y.2)
    (by intros; simp [add_assoc, add_left_comm, add_comm])
    (by intros; simp [mul_add])
    (by intros; simp [add_assoc, add_left_comm, add_comm])
    (by intros; simp [mul_add])

@[simp] theorem directSumAlternatingForm_apply [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (b : LinearMap.BilinForm R M) (c : LinearMap.BilinForm R N) (x y : M × N) :
    directSumAlternatingForm b c x y = b x.1 y.1 + c x.2 y.2 := rfl

/-- **Stability theorem (Vasiu §6.5.1, Segre step).**  A direct sum of perfect
alternating forms is a perfect alternating form. -/
theorem IsPerfectAlternating.directSum [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {b : LinearMap.BilinForm R M} {c : LinearMap.BilinForm R N}
    (hb : IsPerfectAlternating b) (hc : IsPerfectAlternating c) :
    IsPerfectAlternating (directSumAlternatingForm b c) := by
  refine ⟨fun x => by simp [hb.1, hc.1], ⟨?_, ?_⟩⟩
  · intro x y h
    apply Prod.ext
    · apply hb.2.1
      apply LinearMap.ext
      intro z
      have hz := LinearMap.congr_fun h (z, 0)
      simpa using! hz
    · apply hc.2.1
      apply LinearMap.ext
      intro z
      have hz := LinearMap.congr_fun h (0, z)
      simpa using! hz
  · intro f
    obtain ⟨m, hm⟩ := hb.2.2 (f.comp (LinearMap.inl R M N))
    obtain ⟨n, hn⟩ := hc.2.2 (f.comp (LinearMap.inr R M N))
    refine ⟨(m, n), LinearMap.ext fun z => ?_⟩
    have hf : f z = f (z.1, 0) + f (0, z.2) := by
      calc
        f z = f ((z.1, 0) + (0, z.2)) := by congr 1; ext <;> simp
        _ = _ := map_add f _ _
    have hm' := LinearMap.congr_fun hm z.1
    have hn' := LinearMap.congr_fun hn z.2
    simp only [alternatingPairingMap_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply] at hm' hn'
    rw [alternatingPairingMap_apply, directSumAlternatingForm_apply, hf, hm', hn']

/-! ## Stability under a change of coordinates -/

/-- **Transport along a linear isomorphism.**  Pulling a perfect alternating
form back along an isomorphism gives a perfect alternating form.  This is what
lets the lattice-level form of a product context be compared with the direct
sum of the two factor forms. -/
theorem IsPerfectAlternating.congr [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : N ≃ₗ[R] M) {b : LinearMap.BilinForm R M}
    (hb : IsPerfectAlternating b) :
    IsPerfectAlternating (b.compl₁₂ (e : N →ₗ[R] M) (e : N →ₗ[R] M)) := by
  refine ⟨fun x => by simpa using! hb.1 (e x), ⟨?_, ?_⟩⟩
  · intro x y h
    apply e.injective
    apply hb.2.1
    apply LinearMap.ext
    intro w
    have hw := LinearMap.congr_fun h (e.symm w)
    simpa using! hw
  · intro f
    obtain ⟨m, hm⟩ := hb.2.2 (f.comp (e.symm : M →ₗ[R] N))
    refine ⟨e.symm m, LinearMap.ext fun z => ?_⟩
    have hz := LinearMap.congr_fun hm (e z)
    simp only [alternatingPairingMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hz ⊢
    simpa using! hz

end VasiuICM

#print axioms VasiuICM.standardSymplecticOn_isPerfectAlternating
#print axioms VasiuICM.doubledSymplectic_not_isPerfectAlternating
#print axioms VasiuICM.IsPerfectAlternating.directSum
#print axioms VasiuICM.IsPerfectAlternating.congr
