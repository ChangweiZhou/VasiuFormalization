import RequestProject.Reuse.RootsOfUnityPrimePowerTower
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The carrier `PDivisibleGroup` does not encode `p`-divisibility

The structure `VasiuICM.PDivisibleGroup S p` records finite locally free stages
`G_n`, closed-immersion transitions, `p^n G_n = 0` and `G_n ≅ G_{n+1}[p^n]`,
but not that `[p] : G_{n+1} ⟶ G_n` is an fppf epimorphism.  This module proves
that the missing condition `VasiuICM.PDivisibleGroup.IsBarsottiTate` is a
genuine extra condition.

The counterexample is the "constant" tower

```text
G_0 = μ_1,   G_n = μ_p  (n ≥ 1),
```

with transitions the inclusion `μ_1 ⟶ μ_p` and then identities.  Every field of
`PDivisibleGroup` holds over any commutative ring (`muPConstantTower`), but over
`ℂ` and for `p ≥ 2` the morphism `[p] : G_2 ⟶ G_1` is the zero map
`μ_p ⟶ Spec ℂ ⟶ μ_p`, which is not surjective because `μ_p` has at least two
points (`muPConstantTower_not_isBarsottiTate`).

## Main declarations

* `VasiuICM.CommGroupSchemeOver.killedTorsionIso` — if `[k] = 0` on `G` then
  `G ≅ G[k]`.
* `VasiuICM.muPConstantTower` — the constant `μ_p` tower.
* `VasiuICM.muPConstantTower_not_isBarsottiTate`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S : Scheme.{u}} (G : CommGroupSchemeOver S) (k : ℕ)

/-- **A group scheme killed by `k` is its own `k`-torsion**: the actual
isomorphism `G ≅ G[k]` whose inverse is the torsion inclusion. -/
def killedTorsionIso (hk : G.mulByN k = G.hom ≫ G.one) : G.carrier ≅ G.torsionCarrier k where
  hom := pullback.lift (𝟙 _) G.hom (by rw [Category.id_comp, hk])
  inv := G.torsionIncl k
  hom_inv_id := pullback.lift_fst _ _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
      rfl
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact G.torsionIncl_comp_hom k

end CommGroupSchemeOver

section Counterexample

variable (R : Type u) [CommRing R] (p : ℕ) [NeZero p]

/-- `[p^{n+1}] = 0` on `μ_p`. -/
theorem rootsUnity_p_mulByN_pow_succ (n : ℕ) :
    (rootsUnityCommGroupScheme R (p ^ 1)).mulByN (p ^ (n + 1)) =
      (rootsUnityCommGroupScheme R (p ^ 1)).hom ≫ (rootsUnityCommGroupScheme R (p ^ 1)).one := by
  have he : p ^ (n + 1) = p ^ 1 * p ^ n := by rw [pow_one, pow_succ']
  rw [he, CommGroupSchemeOver.mulByN_mul, rootsUnity_mulByN_self, Category.assoc,
    CommGroupSchemeOver.one_comp_mulByN]

/-- The stages of the constant tower: `μ_{p^0}` and then `μ_{p^1}` forever. -/
def muPConstantStage : ℕ → CommGroupSchemeOver (Spec (CommRingCat.of R))
  | 0 => rootsUnityCommGroupScheme R (p ^ 0)
  | _ + 1 => rootsUnityCommGroupScheme R (p ^ 1)

/-- **The constant `μ_p` tower**, an honest inhabitant of `PDivisibleGroup`:
`G_0 = μ_1`, `G_n = μ_p` for `n ≥ 1`, identity transitions from `G_1` on. -/
def muPConstantTower : PDivisibleGroup (Spec (CommRingCat.of R)) p where
  stage := muPConstantStage R p
  finiteLocallyFree n := match n with
    | 0 => rootsUnityCommGroupScheme_finite_flat_lfp R (p ^ 0)
    | _ + 1 => rootsUnityCommGroupScheme_finite_flat_lfp R (p ^ 1)
  transition n := match n with
    | 0 => rootsUnityInclusion R (Nat.pow_dvd_pow p (Nat.zero_le 1))
    | _ + 1 => 𝟙 _
  transition_hom n := match n with
    | 0 => rootsUnityInclusion_over R _
    | _ + 1 => Category.id_comp _
  transition_isClosedImmersion n := match n with
    | 0 => rootsUnityInclusion_isClosedImmersion R _
    | _ + 1 => inferInstanceAs (IsClosedImmersion (𝟙 _))
  killed_by n := match n with
    | 0 => rootsUnity_mulByN_self R (p ^ 0)
    | n + 1 => rootsUnity_p_mulByN_pow_succ R p n
  torsionIso n := match n with
    | 0 => (Over.forget (Spec (CommRingCat.of R))).mapIso (rootsUnityPrimePowerComparison R p 0)
    | n + 1 => (rootsUnityCommGroupScheme R (p ^ 1)).killedTorsionIso (p ^ (n + 1))
        (rootsUnity_p_mulByN_pow_succ R p n)
  torsionIso_comp_incl n := match n with
    | 0 => congrArg (fun q => q.left) (rootsUnityPrimePowerComparison_spec R p 0).1
    | _ + 1 => pullback.lift_fst _ _ _

/-- On the constant tower, `[p] : G_2 ⟶ G_1` is the zero map `μ_p ⟶ S ⟶ μ_p`. -/
theorem muPConstantTower_pMul_one :
    (muPConstantTower R p).pMul 1 =
      (rootsUnityCommGroupScheme R (p ^ 1)).hom ≫ (rootsUnityCommGroupScheme R (p ^ 1)).one := by
  have h := (muPConstantTower R p).pMul_comp_transition 1
  have h1 : (muPConstantTower R p).transition 1 = 𝟙 _ := rfl
  rw [h1, Category.comp_id] at h
  rw [h]
  exact (congrArg (rootsUnityCommGroupScheme R (p ^ 1)).mulByN (pow_one p).symm).trans
    (rootsUnity_mulByN_self R (p ^ 1))

end Counterexample

/-- The evaluation of the coordinate ring of `μ_p` at a `p`-th root of unity
`ζ ∈ ℂ`. -/
def rootsUnityEvalComplex (p : ℕ) (ζ : ℂ) (hζ : ζ ^ p = 1) :
    rootsUnityAlgebra ℂ p →+* ℂ :=
  AdjoinRoot.lift (RingHom.id ℂ) ζ (by simp [hζ])

/-- The point of `μ_p` over `Spec ℂ` given by a `p`-th root of unity. -/
def rootsUnityComplexPoint (p : ℕ) (ζ : ℂ) (hζ : ζ ^ p = 1) :
    Spec (CommRingCat.of (rootsUnityAlgebra ℂ p)) :=
  ⟨RingHom.ker (rootsUnityEvalComplex p ζ hζ), RingHom.ker_isPrime _⟩

lemma rootsUnityComplexPoint_injective (p : ℕ) (ζ ξ : ℂ) (hζ : ζ ^ p = 1) (hξ : ξ ^ p = 1)
    (h : rootsUnityComplexPoint p ζ hζ = rootsUnityComplexPoint p ξ hξ) : ζ = ξ := by
  have hmem : AdjoinRoot.root ((X : ℂ[X]) ^ p - 1) - AdjoinRoot.of _ ζ ∈
      RingHom.ker (rootsUnityEvalComplex p ζ hζ) := by
    simp [RingHom.mem_ker, rootsUnityEvalComplex]
  have h' := congrArg PrimeSpectrum.asIdeal h
  change RingHom.ker (rootsUnityEvalComplex p ζ hζ) = RingHom.ker (rootsUnityEvalComplex p ξ hξ) at h'
  rw [h', RingHom.mem_ker] at hmem
  simp only [rootsUnityEvalComplex, map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of,
    RingHom.id_apply] at hmem
  exact (sub_eq_zero.mp hmem).symm

/-- **The carrier `PDivisibleGroup` does not imply `p`-divisibility.**

For every `p ≥ 2`, the constant tower `μ_1, μ_p, μ_p, …` over `Spec ℂ` is an
honest `PDivisibleGroup`, but it is not Barsotti–Tate: `[p] : G_2 ⟶ G_1` is
the zero map `μ_p ⟶ Spec ℂ ⟶ μ_p`, whose image is a single point, while `μ_p`
has the two distinct points `1` and `ζ_p`. -/
theorem muPConstantTower_not_isBarsottiTate (p : ℕ) [NeZero p] (hp : 2 ≤ p) :
    ¬ (muPConstantTower ℂ p).IsBarsottiTate := by
  intro hBT
  have hs := hBT.surjective_pMul 1
  rw [muPConstantTower_pMul_one] at hs
  have hζ := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζp : ζ ^ (p ^ 1) = 1 := by rw [pow_one]; exact hζ.pow_eq_one
  have h1p : (1 : ℂ) ^ (p ^ 1) = 1 := one_pow _
  have hne : ζ ≠ 1 := hζ.ne_one (by omega)
  obtain ⟨a, ha⟩ := hs.surj (rootsUnityComplexPoint (p ^ 1) ζ hζp)
  obtain ⟨b, hb⟩ := hs.surj (rootsUnityComplexPoint (p ^ 1) 1 h1p)
  rw [Scheme.Hom.comp_apply] at ha hb
  have hab : (rootsUnityCommGroupScheme ℂ (p ^ 1)).hom a =
      (rootsUnityCommGroupScheme ℂ (p ^ 1)).hom b := Subsingleton.elim _ _
  have key : rootsUnityComplexPoint (p ^ 1) ζ hζp = rootsUnityComplexPoint (p ^ 1) 1 h1p := by
    rw [← ha, ← hb]
    exact congrArg (fun w => (rootsUnityCommGroupScheme ℂ (p ^ 1)).one w) hab
  exact hne (rootsUnityComplexPoint_injective _ _ _ _ _ key)

end VasiuICM
