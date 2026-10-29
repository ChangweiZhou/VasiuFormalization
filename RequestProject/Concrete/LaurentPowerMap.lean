import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# The `n`-th power map of `𝔾ₘ` is faithfully flat and finitely presented

This module proves the ring-theoretic core of the **positive witness** for
`AffineGroupHopf.Hom.IsFppfSurjective`: the coordinate map of the `n`-th power
morphism of the multiplicative group,

```text
ψₙ : k[T, T⁻¹] → k[T, T⁻¹],   T ↦ Tⁿ,
```

is a faithfully flat ring map of finite presentation for every `n > 0` and every
nontrivial base ring `k`.  Invertibility of `n` in `k` is *not* needed: the
statement is about flatness and finite presentation, not about étaleness.

The argument is the standard one.  Write `A` for a second copy of `k[T, T⁻¹]`
regarded as the *source* of `ψₙ`, so that `k[T, T⁻¹]` is an `A`-algebra with
`T_A ↦ Tⁿ`.  Then

```text
k[T, T⁻¹] ≅ A[X] / (Xⁿ - T_A)
```

as `A`-algebras: the root of `Xⁿ - T_A` is automatically invertible because
`T_A` is, so the right-hand side already contains an inverse for `T`.  The
right-hand side is free of rank `n` over `A` (`AdjoinRoot.powerBasis'` for the
monic polynomial `Xⁿ - T_A`) and finitely presented
(`Algebra.FinitePresentation.quotient` applied to the finitely generated ideal
`(Xⁿ - T_A)`).  A nonzero free module is faithfully flat.

The source copy is a genuine type synonym `SrcCopy k n` rather than
`k[T, T⁻¹]` itself: a second `Algebra k[T,T⁻¹] k[T,T⁻¹]` instance on the ring
would shadow `Algebra.id` and poison every subsequent instance search.

Main result: `powerRingHom_faithfullyFlat_finitePresentation`.
-/

namespace VasiuICM
namespace LaurentPowerMap

open Polynomial LaurentPolynomial

universe u

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### `T` as a unit -/

/-- `T` as a unit of the Laurent ring, with inverse `T⁻¹`. -/
def tUnit (k : Type u) [CommRing k] : (LaurentPolynomial k)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; norm_num
  inv_val := by rw [← T_add]; norm_num

/-- The integer powers of the unit `T` are the monomials `Tᵐ`. -/
theorem tUnit_zpow_val (m : ℤ) :
    ((tUnit k ^ m : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = T m := by
  induction m using Int.induction_on with
  | zero => show (1 : LaurentPolynomial k) = T 0; rw [T_zero]
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih]; show T _ * T 1 = _; rw [← T_add]
  | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih]
      show T _ * T (-1) = _
      rw [← T_add]
      congr 1

/-! ### The power map and its source copy -/

/-- The coordinate map `T ↦ Tⁿ` of the `n`-th power morphism of `𝔾ₘ`, as a ring
homomorphism of Laurent rings. -/
def powerRingHom (k : Type u) [CommRing k] (n : ℕ) :
    LaurentPolynomial k →+* LaurentPolynomial k :=
  (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.mulLeft (n : ℤ))).toRingHom

theorem powerRingHom_single (n : ℕ) (m : ℤ) (c : k) :
    powerRingHom k n (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single ((n : ℤ) * m) c := by
  show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem powerRingHom_T (n : ℕ) (m : ℤ) : powerRingHom k n (T m) = T ((n : ℤ) * m) :=
  powerRingHom_single n m 1

/-- A copy of the Laurent ring, used as the *source* of the `n`-th power map.
Keeping it a separate type prevents the algebra structure below from shadowing
`Algebra.id` on `k[T, T⁻¹]`. -/
def SrcCopy (k : Type u) [CommRing k] (_n : ℕ) : Type u := LaurentPolynomial k

instance : CommRing (SrcCopy k n) := inferInstanceAs (CommRing (LaurentPolynomial k))

/-- The source copy is the Laurent ring, as a ring. -/
def srcEquiv (k : Type u) [CommRing k] (n : ℕ) : SrcCopy k n ≃+* LaurentPolynomial k :=
  RingEquiv.refl _

/-- `k[T, T⁻¹]` as an algebra over its `n`-th power subring. -/
instance srcAlgebra : Algebra (SrcCopy k n) (LaurentPolynomial k) :=
  ((powerRingHom k n).comp (srcEquiv k n).toRingHom).toAlgebra

theorem srcAlgebraMap (n : ℕ) (x : SrcCopy k n) :
    algebraMap (SrcCopy k n) (LaurentPolynomial k) x = powerRingHom k n (srcEquiv k n x) := rfl

section

variable (k) (n : ℕ)

/-- The monomial `Tᵐ` inside the source copy. -/
def sT (m : ℤ) : SrcCopy k n := (srcEquiv k n).symm (T m)

theorem algebraMap_sT (m : ℤ) :
    algebraMap (SrcCopy k n) (LaurentPolynomial k) (sT k n m) = T ((n : ℤ) * m) := by
  rw [srcAlgebraMap]
  simp only [sT, RingEquiv.apply_symm_apply]
  exact powerRingHom_T n m

theorem sT_mul (a b : ℤ) : sT k n a * sT k n b = sT k n (a + b) := by
  show (T a : LaurentPolynomial k) * T b = T (a + b)
  rw [T_add]

theorem sT_zero : sT k n 0 = 1 := rfl

/-! ### The presentation `k[T,T⁻¹] ≅ A[X]/(Xⁿ - T)` -/

/-- The polynomial `Xⁿ - T` over the source copy. -/
def xPowSubT : (SrcCopy k n)[X] := X ^ n - Polynomial.C (sT k n 1)

theorem xPowSubT_monic (hn : n ≠ 0) : (xPowSubT k n).Monic :=
  Polynomial.monic_X_pow_sub_C _ hn

theorem root_pow_eq : (AdjoinRoot.root (xPowSubT k n)) ^ n
    = algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n)) (sT k n 1) := by
  have h : AdjoinRoot.mk (xPowSubT k n) (xPowSubT k n) = 0 := AdjoinRoot.mk_self
  rw [xPowSubT, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact h

/-- The root of `Xⁿ - T` is a unit, because `T` is. -/
def rootUnit (hn : n ≠ 0) : (AdjoinRoot (xPowSubT k n))ˣ where
  val := AdjoinRoot.root (xPowSubT k n)
  inv := (AdjoinRoot.root (xPowSubT k n)) ^ (n - 1) * algebraMap (SrcCopy k n) _ (sT k n (-1))
  val_inv := by
    have h1 : AdjoinRoot.root (xPowSubT k n) * (AdjoinRoot.root (xPowSubT k n)) ^ (n - 1)
        = (AdjoinRoot.root (xPowSubT k n)) ^ n := by rw [← pow_succ']; congr 1; omega
    rw [← mul_assoc, h1, root_pow_eq, ← map_mul, sT_mul]
    simp [sT_zero]
  inv_val := by
    have h1 : (AdjoinRoot.root (xPowSubT k n)) ^ (n - 1) * AdjoinRoot.root (xPowSubT k n)
        = (AdjoinRoot.root (xPowSubT k n)) ^ n := by rw [← pow_succ]; congr 1; omega
    rw [mul_comm _ (algebraMap _ _ _), mul_assoc, h1, root_pow_eq, ← map_mul, sT_mul]
    simp [sT_zero]

@[simp] theorem rootUnit_val (hn : n ≠ 0) :
    ((rootUnit k n hn : (AdjoinRoot (xPowSubT k n))ˣ) : AdjoinRoot (xPowSubT k n))
      = AdjoinRoot.root (xPowSubT k n) := rfl

/-- The comparison map `A[X]/(Xⁿ - T) → k[T, T⁻¹]`, `root ↦ T`. -/
def toLaurent : AdjoinRoot (xPowSubT k n) →ₐ[SrcCopy k n] LaurentPolynomial k :=
  AdjoinRoot.liftAlgHom (xPowSubT k n) (Algebra.ofId (SrcCopy k n) (LaurentPolynomial k)) (T 1) (by
    show Polynomial.eval₂ (algebraMap (SrcCopy k n) (LaurentPolynomial k)) (T 1)
        (xPowSubT k n) = 0
    rw [xPowSubT, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, algebraMap_sT, T_pow, mul_one, sub_self])

theorem toLaurent_root : toLaurent k n (AdjoinRoot.root (xPowSubT k n)) = T 1 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The inverse comparison map `k[T, T⁻¹] → A[X]/(Xⁿ - T)`, `T ↦ root`. -/
def fromLaurent (hn : n ≠ 0) : LaurentPolynomial k →+* AdjoinRoot (xPowSubT k n) :=
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))).comp
      ((srcEquiv k n).symm.toRingHom.comp (LaurentPolynomial.C : k →+* LaurentPolynomial k)))
    ((Units.coeHom (AdjoinRoot (xPowSubT k n))).comp (zpowersHom _ (rootUnit k n hn)))
    (fun _ _ => Commute.all _ _)

theorem fromLaurent_single (hn : n ≠ 0) (m : ℤ) (c : k) :
    fromLaurent k n hn (AddMonoidAlgebra.single m c)
      = algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))
          ((srcEquiv k n).symm (LaurentPolynomial.C c))
        * ((rootUnit k n hn ^ m : (AdjoinRoot (xPowSubT k n))ˣ) : AdjoinRoot (xPowSubT k n)) := by
  show AddMonoidAlgebra.liftNC _ _ _ = _
  rw [AddMonoidAlgebra.liftNC_single]
  rfl

theorem toLaurent_rootUnit_map (hn : n ≠ 0) :
    Units.map (toLaurent k n).toRingHom.toMonoidHom (rootUnit k n hn) = tUnit k := by
  apply Units.ext
  show toLaurent k n (AdjoinRoot.root (xPowSubT k n)) = T 1
  exact toLaurent_root k n

/-- `toLaurent` is a retraction of `fromLaurent`. -/
theorem toLaurent_fromLaurent (hn : n ≠ 0) (x : LaurentPolynomial k) :
    toLaurent k n (fromLaurent k n hn x) = x := by
  have key : ((toLaurent k n).toRingHom.comp (fromLaurent k n hn))
      = RingHom.id (LaurentPolynomial k) := by
    refine AddMonoidAlgebra.ringHom_ext ?_ ?_
    · intro r
      show toLaurent k n (fromLaurent k n hn (AddMonoidAlgebra.single 0 r))
          = AddMonoidAlgebra.single 0 r
      rw [fromLaurent_single, zpow_zero]
      show toLaurent k n (algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))
        ((srcEquiv k n).symm (LaurentPolynomial.C r)) * 1) = _
      rw [mul_one, AlgHom.commutes, srcAlgebraMap, RingEquiv.apply_symm_apply]
      exact powerRingHom_single n 0 r
    · intro m
      show toLaurent k n (fromLaurent k n hn (AddMonoidAlgebra.single m 1))
          = AddMonoidAlgebra.single m 1
      rw [fromLaurent_single]
      have h1 : ((srcEquiv k n).symm (LaurentPolynomial.C (1 : k))) = 1 := by simp
      rw [h1, map_one, one_mul]
      have h2 : toLaurent k n ((rootUnit k n hn ^ m : (AdjoinRoot (xPowSubT k n))ˣ)
          : AdjoinRoot (xPowSubT k n))
          = ((Units.map (toLaurent k n).toRingHom.toMonoidHom (rootUnit k n hn ^ m)) :
              (LaurentPolynomial k)ˣ) := rfl
      rw [h2, map_zpow, toLaurent_rootUnit_map, tUnit_zpow_val]
      rfl
  exact congrArg (fun f => f x) key

/-- `T` as a unit of the source copy. -/
def sTUnit : (SrcCopy k n)ˣ := Units.map (srcEquiv k n).symm.toRingHom.toMonoidHom (tUnit k)

theorem sTUnit_zpow_val (m : ℤ) :
    ((sTUnit k n ^ m : (SrcCopy k n)ˣ) : SrcCopy k n) = sT k n m := by
  rw [sTUnit, ← map_zpow]
  show (srcEquiv k n).symm ((tUnit k ^ m : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = _
  rw [tUnit_zpow_val]
  rfl

theorem rootUnit_pow_n (hn : n ≠ 0) :
    (rootUnit k n hn) ^ n
      = Units.map (algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))).toMonoidHom
          (sTUnit k n) := by
  apply Units.ext
  show (AdjoinRoot.root (xPowSubT k n)) ^ n
      = algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))
          ((sTUnit k n : (SrcCopy k n)ˣ) : SrcCopy k n)
  rw [root_pow_eq]
  rfl

/-- `fromLaurent` is `A`-linear: it takes the `n`-th power map to the structure map. -/
theorem fromLaurent_algebraMap (hn : n ≠ 0) (x : LaurentPolynomial k) :
    fromLaurent k n hn (powerRingHom k n x)
      = algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n)) ((srcEquiv k n).symm x) := by
  have key : (fromLaurent k n hn).comp (powerRingHom k n)
      = (algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))).comp
          (srcEquiv k n).symm.toRingHom := by
    refine AddMonoidAlgebra.ringHom_ext ?_ ?_
    · intro r
      show fromLaurent k n hn (powerRingHom k n (AddMonoidAlgebra.single 0 r))
          = algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))
            ((srcEquiv k n).symm (AddMonoidAlgebra.single 0 r))
      rw [powerRingHom_single, mul_zero, fromLaurent_single, zpow_zero]
      show _ * (1 : AdjoinRoot (xPowSubT k n)) = _
      rw [mul_one]
      rfl
    · intro m
      show fromLaurent k n hn (powerRingHom k n (AddMonoidAlgebra.single m 1))
          = algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))
            ((srcEquiv k n).symm (AddMonoidAlgebra.single m 1))
      rw [powerRingHom_single, fromLaurent_single]
      have h1 : ((srcEquiv k n).symm (LaurentPolynomial.C (1 : k))) = 1 := by simp
      rw [h1, map_one, one_mul, zpow_mul, zpow_natCast, rootUnit_pow_n, ← map_zpow]
      show algebraMap (SrcCopy k n) (AdjoinRoot (xPowSubT k n))
          ((sTUnit k n ^ m : (SrcCopy k n)ˣ) : SrcCopy k n) = _
      rw [sTUnit_zpow_val]
      rfl
  exact congrArg (fun f => f x) key

theorem fromLaurent_surjective (hn : n ≠ 0) : Function.Surjective (fromLaurent k n hn) := by
  intro x
  induction x using AdjoinRoot.induction_on with
  | _ p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
    | monomial i a =>
      refine ⟨powerRingHom k n ((srcEquiv k n) a) * T i, ?_⟩
      rw [map_mul, fromLaurent_algebraMap]
      have hgT : fromLaurent k n hn (T i) = (AdjoinRoot.root (xPowSubT k n)) ^ i := by
        show fromLaurent k n hn (AddMonoidAlgebra.single (i : ℤ) 1) = _
        rw [fromLaurent_single]
        have h1 : ((srcEquiv k n).symm (LaurentPolynomial.C (1 : k))) = 1 := by simp
        rw [h1, map_one, one_mul, zpow_natCast]
        rfl
      rw [hgT, RingEquiv.symm_apply_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
        map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]

theorem toLaurent_bijective (hn : n ≠ 0) : Function.Bijective (toLaurent k n) := by
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := fromLaurent_surjective k n hn a
    obtain ⟨b', rfl⟩ := fromLaurent_surjective k n hn b
    rw [toLaurent_fromLaurent, toLaurent_fromLaurent] at hab
    rw [hab]
  · intro x
    exact ⟨fromLaurent k n hn x, toLaurent_fromLaurent k n hn x⟩

/-- **`A[X]/(Xⁿ - T) ≅ k[T, T⁻¹]`** over the `n`-th power subring `A`. -/
def adjoinRootEquiv (hn : n ≠ 0) :
    AdjoinRoot (xPowSubT k n) ≃ₐ[SrcCopy k n] LaurentPolynomial k :=
  AlgEquiv.ofBijective (toLaurent k n) (toLaurent_bijective k n hn)

/-- `k[T, T⁻¹]` is free of rank `n` over its `n`-th power subring. -/
theorem laurent_free (hn : n ≠ 0) : Module.Free (SrcCopy k n) (LaurentPolynomial k) := by
  haveI : Module.Free (SrcCopy k n) (AdjoinRoot (xPowSubT k n)) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' (xPowSubT_monic k n hn)).basis
  exact Module.Free.of_equiv (adjoinRootEquiv k n hn).toLinearEquiv

/-- `k[T, T⁻¹]` is finitely presented over its `n`-th power subring. -/
theorem laurent_finitePresentation (hn : n ≠ 0) :
    Algebra.FinitePresentation (SrcCopy k n) (LaurentPolynomial k) := by
  haveI : Algebra.FinitePresentation (SrcCopy k n) (Polynomial (SrcCopy k n)) :=
    Algebra.FinitePresentation.polynomial _ _
  haveI : Algebra.FinitePresentation (SrcCopy k n) (AdjoinRoot (xPowSubT k n)) :=
    Algebra.FinitePresentation.quotient (I := Ideal.span {xPowSubT k n})
      (Submodule.fg_span_singleton _)
  exact Algebra.FinitePresentation.equiv (adjoinRootEquiv k n hn)

theorem algebraMap_src_eq :
    (algebraMap (SrcCopy k n) (LaurentPolynomial k)) = powerRingHom k n := rfl

/-- **The `n`-th power map on the Laurent ring is faithfully flat and of finite
presentation**, for every `n > 0` and every nontrivial base ring. -/
theorem powerRingHom_faithfullyFlat_finitePresentation [Nontrivial k] (hn : n ≠ 0) :
    (powerRingHom k n).FaithfullyFlat ∧ (powerRingHom k n).FinitePresentation := by
  haveI := laurent_free k n hn
  haveI : Module.FaithfullyFlat (SrcCopy k n) (LaurentPolynomial k) :=
    Module.FaithfullyFlat.instOfNontrivialOfFree _ _
  haveI := laurent_finitePresentation k n hn
  have h1 : (algebraMap (SrcCopy k n) (LaurentPolynomial k)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have h2 : (algebraMap (SrcCopy k n) (LaurentPolynomial k)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  rw [algebraMap_src_eq] at h1 h2
  exact ⟨h1, h2⟩

end

end

end LaurentPowerMap
end VasiuICM

#print axioms VasiuICM.LaurentPowerMap.adjoinRootEquiv
#print axioms VasiuICM.LaurentPowerMap.powerRingHom_faithfullyFlat_finitePresentation
