import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic
import RequestProject.Concrete.LocalizedIntegers
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import RequestProject.Vasiu.StandardModularFineLevelThreeComponentField

/-!
# The integral cyclotomic component base

The explicit algebra R[X]/(X^2+X+1) is free of rank two and, when 3 is
invertible, etale. Conjugation is a nonidentity involution with fixed ring R;
the subgroup it generates is finite and satisfies Mathlib's IsGaloisGroup.

Over the fixed IntLocalizedAt p hp this algebra is a domain, and its spectrum
map is finite, etale (p >= 5), and surjective. This is the component-splitting
arithmetic prerequisite, not a replacement for the reflex-field extension.
The tensor torsor identity, quotient in schemes, and comparison with the
Va3 production components are not asserted here.
-/

noncomputable section
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
open Polynomial
namespace VasiuICM.StandardModularIntegralComponentBase
variable (R : Type*) [CommRing R]
def polynomial : R[X] := X ^ 2 + X + 1
theorem monic : (polynomial R).Monic := by
  unfold polynomial
  monicity
  norm_num

def pair (u : Rˣ) (hu : (u : R) = 3) : StandardEtalePair R where
  f := polynomial R
  monic_f := monic R
  g := 1
  cond := by
    refine ⟨-(2 * X + 1) * C (↑(u⁻¹) : R), 4 * C (↑(u⁻¹) : R), 0, ?_⟩
    have h : (3 : R[X]) * C (↑(u⁻¹) : R) = 1 := by
      rw [← map_ofNat C, ← map_mul, ← hu, Units.mul_inv, map_one]
    simp only [polynomial, derivative_add, derivative_pow, derivative_X,
      derivative_one, Nat.cast_ofNat, map_ofNat, mul_one, add_zero, pow_zero]
    calc
      _ = 3 * C (↑(u⁻¹) : R) := by ring
      _ = 1 := h

theorem etale (h3 : IsUnit (3 : R)) : Algebra.Etale R (AdjoinRoot (polynomial R)) := by
  obtain ⟨u, hu⟩ := h3
  let P := pair R u hu
  let e := P.equivAwayAdjoinRoot
  have hunit : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk P.f 1)
    rw [map_one]
    exact isUnit_one
  let e' := (IsLocalization.atUnit (AdjoinRoot P.f)
    (Localization.Away (AdjoinRoot.mk P.f P.g)) _ hunit).restrictScalars R
  exact Algebra.Etale.of_equiv (e.trans e'.symm)


abbrev Extension := AdjoinRoot (polynomial R)
instance : Module.Free R (Extension R) := (monic R).free_adjoinRoot
instance : Module.Finite R (Extension R) := (monic R).finite_adjoinRoot

theorem root_relation :
    AdjoinRoot.root (polynomial R) ^ 2 + AdjoinRoot.root (polynomial R) + 1 = 0 := by
  -- Mathlib v4.34: `simp` no longer unfolds `eval₂` of the explicit polynomial on its own.
  have h := AdjoinRoot.eval₂_root (polynomial R)
  rw [polynomial, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at h
  exact h

def conjugationHom : Extension R →ₐ[R] Extension R :=
  AdjoinRoot.liftAlgHom (polynomial R) (Algebra.ofId R (Extension R))
    (-AdjoinRoot.root (polynomial R) - 1) (by
      -- Mathlib v4.34: `simp` does not rewrite `eval₂` here; rewrite step by step.
      show eval₂ _ _ (X ^ 2 + X + 1 : R[X]) = 0
      rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
      first
        | linear_combination root_relation R
        | (convert root_relation R using 1; unfold polynomial; ring))

@[simp] theorem conjugationHom_root :
    conjugationHom R (AdjoinRoot.root (polynomial R)) =
      -AdjoinRoot.root (polynomial R) - 1 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem conjugationHom_involutive : Function.Involutive (conjugationHom R) := by
  have h : (conjugationHom R).comp (conjugationHom R) = AlgHom.id R (Extension R) := by
    apply AdjoinRoot.algHom_ext
    simp
  intro x
  exact DFunLike.congr_fun h x

def conjugation : Extension R ≃ₐ[R] Extension R :=
  AlgEquiv.ofAlgHom (conjugationHom R) (conjugationHom R)
    (by ext; simp) (by ext; simp)

theorem degree [Nontrivial R] : (polynomial R).natDegree = 2 := by
  unfold polynomial
  compute_degree
  norm_num

def basis [Nontrivial R] : Module.Basis (Fin 2) R (Extension R) :=
  ((AdjoinRoot.powerBasis' (monic R)).basis).reindex (finCongr (degree R))

@[simp] theorem basis_zero [Nontrivial R] : basis R 0 = 1 := by
  simp only [basis, Module.Basis.reindex_apply]
  rw [(AdjoinRoot.powerBasis' (monic R)).basis_eq_pow]
  rfl

@[simp] theorem basis_one [Nontrivial R] :
    basis R 1 = AdjoinRoot.root (polynomial R) := by
  simp only [basis, Module.Basis.reindex_apply]
  rw [(AdjoinRoot.powerBasis' (monic R)).basis_eq_pow]
  exact pow_one _


theorem expansion [Nontrivial R] (x : Extension R) :
    x = (basis R).repr x 0 • (1 : Extension R) +
      (basis R).repr x 1 • AdjoinRoot.root (polynomial R) := by
  simpa only [Fin.sum_univ_two, basis_zero, basis_one] using! ((basis R).sum_repr x).symm

theorem conjugation_fixed_iff [Nontrivial R] (x : Extension R) :
    conjugationHom R x = x ↔ ∃ a : R, algebraMap R (Extension R) a = x := by
  constructor
  · intro hx
    have hcoord := congrArg (fun y => (basis R).repr y 0) hx
    rw [expansion R x] at hcoord
    simp only [map_add, map_smul, map_one, conjugationHom_root,
      sub_eq_add_neg, smul_add, smul_neg, map_neg] at hcoord
    have hre : (basis R).repr (AdjoinRoot.root (polynomial R)) =
        Finsupp.single 1 1 := by
      rw [← basis_one R, Module.Basis.repr_self]
    have hon : (basis R).repr (1 : Extension R) = Finsupp.single 0 1 := by
      rw [← basis_zero R, Module.Basis.repr_self]
    simp [hre, hon] at hcoord
    have hb : (basis R).repr x 1 = 0 := hcoord
    refine ⟨(basis R).repr x 0, ?_⟩
    conv_rhs => rw [expansion R x, hb, zero_smul, add_zero]
    simp only [Algebra.smul_def, mul_one]
  · rintro ⟨a, rfl⟩
    exact (conjugationHom R).commutes a


theorem structureMap_injective [Nontrivial R] :
    Function.Injective (algebraMap R (Extension R)) := by
  intro a b h
  have hon : (basis R).repr (1 : Extension R) = Finsupp.single 0 1 := by
    rw [← basis_zero R, Module.Basis.repr_self]
  have h' := congrArg (fun x => (basis R).repr x 0) h
  have ha (r : R) : algebraMap R (Extension R) r = r • (1 : Extension R) := by
    simp [Algebra.smul_def]
  rw [ha a, ha b] at h'
  simpa only [map_smul, hon, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] using h'

instance [Nontrivial R] : Nontrivial (Extension R) :=
  Function.Injective.nontrivial (structureMap_injective R)

theorem faithfullyFlat [Nontrivial R] : Module.FaithfullyFlat R (Extension R) :=
  inferInstance

open VasiuICM AlgebraicGeometry
variable (p : ℕ) (hp : p.Prime)

theorem integral_three_unit (h : 5 ≤ p) : IsUnit (3 : IntLocalizedAt p hp) := by
  have hm : (3 : ℤ) ∈ intPrimeCompl p hp := by
    rw [mem_intPrimeCompl_iff hp]
    intro hd
    have hd' : p ∣ 3 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by decide : 0 < 3) hd'
    omega
  simpa using! IsLocalization.map_units (IntLocalizedAt p hp)
    (⟨3, hm⟩ : intPrimeCompl p hp)

def integralBaseMap :
    Spec (CommRingCat.of (Extension (IntLocalizedAt p hp))) ⟶
      Spec (CommRingCat.of (IntLocalizedAt p hp)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (IntLocalizedAt p hp) _))

theorem integralBaseMap_finite : IsFinite (integralBaseMap p hp) := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem integralBaseMap_etale (h : 5 ≤ p) : Etale (integralBaseMap p hp) := by
  letI := etale (IntLocalizedAt p hp) (integral_three_unit p hp h)
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact RingHom.etale_algebraMap.mpr inferInstance

theorem integralBaseMap_surjective : Surjective (integralBaseMap p hp) := by
  exact ((flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (faithfullyFlat (IntLocalizedAt p hp)))).2

theorem fixedSubalgebra [Nontrivial R] :
    AlgHom.equalizer (conjugationHom R) (AlgHom.id R (Extension R)) = ⊥ := by
  ext x
  exact (conjugation_fixed_iff R x).trans Algebra.mem_bot.symm

theorem conjugation_ne_id [Nontrivial R] : conjugation R ≠ AlgEquiv.refl := by
  intro h
  have hx : conjugationHom R (AdjoinRoot.root (polynomial R)) =
      AdjoinRoot.root (polynomial R) := by
    simpa only [conjugation, AlgEquiv.ofAlgHom, AlgEquiv.refl] using!
      DFunLike.congr_fun h (AdjoinRoot.root (polynomial R))
  have hc := congrArg (fun x => (basis R).repr x 0) hx
  rw [conjugationHom_root] at hc
  have hre : (basis R).repr (AdjoinRoot.root (polynomial R)) =
      Finsupp.single 1 1 := by rw [← basis_one R, Module.Basis.repr_self]
  have hon : (basis R).repr (1 : Extension R) = Finsupp.single 0 1 := by
    rw [← basis_zero R, Module.Basis.repr_self]
  simpa [map_sub, hre, hon] using! hc


theorem integralPolynomial_irreducible : Irreducible (polynomial (IntLocalizedAt p hp)) := by
  apply (monic (IntLocalizedAt p hp)).isPrimitive.irreducible_of_irreducible_map_of_injective
    (intLocalizedAt_algebraMap_injective p hp)
  simpa [polynomial, StandardModularComponentField.polynomial] using!
    StandardModularComponentField.polynomial_irreducible

instance integralExtension_isDomain : IsDomain (Extension (IntLocalizedAt p hp)) :=
  AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp (integralPolynomial_irreducible p hp))



theorem rank_two [Nontrivial R] : Module.finrank R (Extension R) = 2 := by
  simpa using! Module.finrank_eq_card_basis (basis R)

def galoisGroup := Subgroup.zpowers (conjugation R)

theorem conjugation_sq : conjugation R ^ 2 = 1 := by
  rw [pow_two]
  ext x
  exact conjugationHom_involutive R x

instance : Finite (galoisGroup R) := by
  have h : IsOfFinOrder (conjugation R) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, conjugation_sq R⟩
  exact Set.Finite.to_subtype h.finite_zpowers

instance : MulSemiringAction (galoisGroup R) (Extension R) :=
  inferInstanceAs (MulSemiringAction (Subgroup.zpowers (conjugation R)) (Extension R))

theorem isGaloisGroup [Nontrivial R] : IsGaloisGroup (galoisGroup R) R (Extension R) where
  faithful := inferInstance
  commutes := inferInstance
  isInvariant := ⟨fun x hx => (conjugation_fixed_iff R x).mp
    (hx ⟨conjugation R, Subgroup.mem_zpowers _⟩)⟩

end VasiuICM.StandardModularIntegralComponentBase
