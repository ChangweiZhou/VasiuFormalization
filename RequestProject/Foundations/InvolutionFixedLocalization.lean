import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of the fixed algebra of an involution

The integral order-two deck quotient used in the modular Va3 construction
must be compared with its actual generic fibre, rather than merely evaluated
at the rational base ring. This file proves the needed algebraic step.

For compatible algebra endomorphisms on an algebra and its localization at
base-ring denominators, the fixed algebra localizes to the fixed algebra,
provided the source endomorphism is an involution and 2 is a unit. An invariant
fraction is represented by averaging its numerator. The proof allows zero
divisors and does not assume the localization map is injective.

For the modular application, the base is the actual localization at p with
p at least 5; the deck involution and its compatibility with the coordinate
localization already occur in StandardModularIntegralDeckInvolution. This
lemma does not identify an arbitrary finite quotient with a Shimura variety.
-/

noncomputable section
namespace VasiuICM.InvolutionFixedLocalization
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- The actual fixed subalgebra, as the equalizer of the endomorphism and
the identity. -/
abbrev fixed (sigma : A →ₐ[R] A) : Subalgebra R A :=
  AlgHom.equalizer sigma (AlgHom.id R A)

/-- A fixed element which is a unit in the ambient algebra is a unit in
the fixed algebra: its inverse is fixed as well. -/
theorem isUnit_of_isUnit_val (sigma : A →ₐ[R] A) (x : fixed sigma)
    (hx : IsUnit (x : A)) : IsUnit x := by
  obtain ⟨w, hw⟩ := hx
  have hwfix : sigma (w : A) = (w : A) := by
    rw [hw]
    exact x.property
  have hprod : (w : A) * sigma (↑(w⁻¹) : A) = 1 := by
    rw [← hwfix, ← map_mul]
    simp
  have hinv : sigma (↑(w⁻¹) : A) = ↑(w⁻¹) := by
    calc
      sigma (↑(w⁻¹) : A) = ((↑(w⁻¹) : A) * (w : A)) * sigma (↑(w⁻¹) : A) := by simp
      _ = (↑(w⁻¹) : A) * ((w : A) * sigma (↑(w⁻¹) : A)) := mul_assoc _ _ _
      _ = ↑(w⁻¹) := by rw [hprod, mul_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨↑(w⁻¹), hinv⟩, ?_⟩
  apply Subtype.ext
  change (x : A) * (↑(w⁻¹) : A) = 1
  rw [← hw]
  simp

variable [Algebra A B] [IsScalarTower R A B]

/-- The actual localization map restricts to the equalizer subalgebras. -/
def fixedMap (sigma : A →ₐ[R] A) (tau : B →ₐ[R] B)
    (hcompat : ∀ a, tau (algebraMap A B a) = algebraMap A B (sigma a)) :
    fixed sigma →ₐ[R] fixed tau where
  toFun a := ⟨algebraMap A B a, by
    change tau (algebraMap A B a) = algebraMap A B a
    rw [hcompat]
    exact congrArg (algebraMap A B) a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (IsScalarTower.algebraMap_apply R A B r).symm

@[simp] theorem fixedMap_val (sigma : A →ₐ[R] A) (tau : B →ₐ[R] B)
    (hcompat : ∀ a, tau (algebraMap A B a) = algebraMap A B (sigma a))
    (a : fixed sigma) :
    (fixedMap sigma tau hcompat a : B) = algebraMap A B (a : A) := rfl

/-- Localization at base-ring denominators commutes with the fixed algebra
of a compatible involution when 2 is invertible. -/
theorem isLocalization_fixed (M : Submonoid R)
    [IsLocalization (Algebra.algebraMapSubmonoid A M) B]
    (sigma : A →ₐ[R] A) (tau : B →ₐ[R] B)
    (hsigma : Function.Involutive sigma)
    (hcompat : ∀ a, tau (algebraMap A B a) = algebraMap A B (sigma a))
    (h2 : IsUnit (2 : R)) :
    letI : Algebra (fixed sigma) (fixed tau) :=
      (fixedMap sigma tau hcompat).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (fixed sigma) M) (fixed tau) := by
  letI : Algebra (fixed sigma) (fixed tau) :=
    (fixedMap sigma tau hcompat).toRingHom.toAlgebra
  let v : R := ↑(h2.unit⁻¹)
  have hv : v * 2 = 1 := by
    simpa only [v, h2.unit_spec] using! h2.unit.inv_mul
  have hvA : algebraMap R A v * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using! congrArg (algebraMap R A) hv
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · intro s
    apply isUnit_of_isUnit_val tau
    obtain ⟨r, hr, hrs⟩ := s.property
    change IsUnit (algebraMap A B (s.val : A))
    have hs : (s.val : A) = algebraMap R A r := congrArg Subtype.val hrs.symm
    rw [hs]
    exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid A M) B
      ⟨algebraMap R A r, ⟨r, hr, rfl⟩⟩
  · intro z
    obtain ⟨⟨a, s⟩, has⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid A M) (z : B)
    obtain ⟨r, hr, hrs⟩ := s.property
    have hsfix : tau (algebraMap A B (s : A)) = algebraMap A B (s : A) := by
      rw [← hrs, ← IsScalarTower.algebraMap_apply R A B, tau.commutes]
    have hafix : tau (algebraMap A B a) = algebraMap A B a := by
      rw [← has, map_mul, z.property, hsfix]
      rfl
    let a' : A := algebraMap R A v * (a + sigma a)
    have ha' : sigma a' = a' := by
      dsimp only [a']
      rw [map_mul, sigma.commutes, map_add, hsigma a, add_comm]
    have hmapa' : algebraMap A B a' = algebraMap A B a := by
      dsimp only [a']
      rw [map_mul, map_add, ← hcompat a, hafix, ← two_mul, ← mul_assoc]
      have hvB : algebraMap A B (algebraMap R A v) * 2 = 1 := by
        simpa only [map_mul, map_ofNat, map_one] using! congrArg (algebraMap A B) hvA
      rw [hvB, one_mul]
    refine ⟨⟨⟨a', ha'⟩, ⟨algebraMap R (fixed sigma) r, ⟨r, hr, rfl⟩⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : B) * algebraMap A B (algebraMap R A r) = algebraMap A B a'
    rw [hmapa', hrs]
    exact has
  · intro x y hxy
    have hval : algebraMap A B (x : A) = algebraMap A B (y : A) :=
      congrArg Subtype.val hxy
    obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq
      (M := Algebra.algebraMapSubmonoid A M) hval
    obtain ⟨r, hr, hrs⟩ := s.property
    refine ⟨⟨algebraMap R (fixed sigma) r, ⟨r, hr, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change algebraMap R A r * (x : A) = algebraMap R A r * (y : A)
    rwa [hrs]

end VasiuICM.InvolutionFixedLocalization
#print axioms VasiuICM.InvolutionFixedLocalization.isLocalization_fixed
