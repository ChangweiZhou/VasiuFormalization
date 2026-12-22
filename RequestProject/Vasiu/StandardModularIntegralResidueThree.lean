import RequestProject.Vasiu.StandardModularGL2PrimeToPPrincipalLevel
import Mathlib.NumberTheory.Padics.RingHoms

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

open IsDedekindDomain
namespace VasiuICM
noncomputable section

def levelThreePrime : Nat.Primes := ⟨3, by decide⟩

def levelThreePlace : HeightOneSpectrum ℤ :=
  Rat.HeightOneSpectrum.primesEquiv.symm levelThreePrime

def levelThreeCompletionEquiv : PadicInt 3 ≃+* levelThreePlace.adicCompletionIntegers ℚ := by
  letI : Algebra ℤ (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm
    levelThreePrime).adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (PadicInt.adicCompletionIntegersEquiv ℤ levelThreePrime).toRingEquiv

def levelThreeCompletionInverse : levelThreePlace.adicCompletionIntegers ℚ ≃+* PadicInt 3 :=
  levelThreeCompletionEquiv.symm

def integralFiniteAdeleModThree : RationalFiniteAdeleIntegralProduct →+* ZMod 3 where
  toFun x := PadicInt.toZMod (levelThreeCompletionInverse (x levelThreePlace))
  map_one' := by simp only [Pi.one_apply, map_one]
  map_zero' := by simp only [Pi.zero_apply, map_zero]
  map_add' x y := by
    have h : levelThreeCompletionInverse (x levelThreePlace + y levelThreePlace) =
        levelThreeCompletionInverse (x levelThreePlace) +
          levelThreeCompletionInverse (y levelThreePlace) :=
      levelThreeCompletionInverse.map_add' _ _
    rw [Pi.add_apply, h, map_add]
  map_mul' x y := by simp only [Pi.mul_apply, map_mul]

theorem integralFiniteAdeleModThree_apply (x : RationalFiniteAdeleIntegralProduct) :
    integralFiniteAdeleModThree x =
      PadicInt.toZMod (levelThreeCompletionInverse (x levelThreePlace)) := rfl

private theorem three_unit_away (v : HeightOneSpectrum ℤ) (hv : v ≠ levelThreePlace) :
    IsUnit (3 : v.adicCompletionIntegers ℚ) := by
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  have hp : (Rat.HeightOneSpectrum.primesEquiv v).val ≠ 3 := by
    intro h
    apply hv
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact (Subtype.ext h).trans (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _).symm
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hu : IsUnit (e (3 : v.adicCompletionIntegers ℚ)) := by
    rw [map_ofNat, PadicInt.isUnit_iff]
    change ‖((3 : ℕ) : PadicInt (Rat.HeightOneSpectrum.primesEquiv v))‖ = 1
    rw [PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Rat.HeightOneSpectrum.primesEquiv v).property (by decide)).mpr hp
  have h := hu.map e.symm.toRingEquiv.toRingHom
  change IsUnit (e.symm (e (3 : v.adicCompletionIntegers ℚ))) at h
  rw [e.symm_apply_apply] at h
  exact h

private theorem local_three_divisible (x : levelThreePlace.adicCompletionIntegers ℚ)
    (hx : PadicInt.toZMod (levelThreeCompletionInverse x) = 0) :
    ∃ y : levelThreePlace.adicCompletionIntegers ℚ, x = 3*y := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at hx
  obtain ⟨y,hy⟩ := hx
  refine ⟨levelThreeCompletionEquiv y, ?_⟩
  have h := congrArg levelThreeCompletionInverse.symm hy
  simpa only [map_mul, map_natCast, RingEquiv.symm_apply_apply] using! h

private theorem pi_three_divisible {ι : Type} (R : ι → Type) [∀ i, CommRing (R i)]
    (x : ∀ i, R i) (h : ∀ i, ∃ y : R i, x i = 3*y) :
    ∃ y : ∀ i, R i, x = 3*y := by
  choose y hy using h
  exact ⟨y, funext hy⟩

private theorem three_divisible_of_unit {R : Type} [CommRing R]
    (x : R) (h : IsUnit (3 : R)) : ∃ y : R, x = 3*y := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.inv * x, ?_⟩
  rw [← hu, ← mul_assoc, u.val_inv, one_mul]

private theorem pi_three_divisible_at {ι : Type} (R : ι → Type) [∀ i, CommRing (R i)]
    (x : ∀ i, R i) (i₀ : ι) (h₀ : ∃ y : R i₀, x i₀ = 3*y)
    (hu : ∀ i, i ≠ i₀ → IsUnit (3 : R i)) : ∃ y : ∀ i, R i, x = 3*y := by
  classical
  apply pi_three_divisible R x
  intro i
  by_cases h : i = i₀
  · subst i
    exact h₀
  · exact three_divisible_of_unit (x i) (hu i h)

private theorem mod_three_zero_of_divisible {R : Type} [CommRing R]
    (f : R →+* ZMod 3) (x : R) (h : ∃ y : R, x = 3*y) : f x = 0 := by
  rcases h with ⟨y,rfl⟩
  rw [map_mul, map_ofNat, show (3 : ZMod 3) = 0 by decide, zero_mul]

theorem integralFiniteAdeleModThree_eq_zero_iff (x : RationalFiniteAdeleIntegralProduct) :
    integralFiniteAdeleModThree x = 0 ↔ ∃ y : RationalFiniteAdeleIntegralProduct, x = 3*y := by
  constructor
  · intro hx
    rw [integralFiniteAdeleModThree_apply] at hx
    have hlocal := local_three_divisible (x levelThreePlace) hx
    exact pi_three_divisible_at _ x levelThreePlace hlocal three_unit_away
  · exact mod_three_zero_of_divisible integralFiniteAdeleModThree x

theorem integralFiniteAdeleModThree_surjective : Function.Surjective integralFiniteAdeleModThree := by
  intro x
  refine ⟨(x.val : RationalFiniteAdeleIntegralProduct), ?_⟩
  rw [map_natCast]
  exact ZMod.natCast_zmod_val x

theorem integralFiniteAdeleModThree_ker :
    RingHom.ker integralFiniteAdeleModThree = Ideal.span {(3 : RationalFiniteAdeleIntegralProduct)} := by
  ext x
  rw [RingHom.mem_ker, integralFiniteAdeleModThree_eq_zero_iff, Ideal.mem_span_singleton]
  rfl

theorem integralFiniteAdeleModThree_eq_zero_iff_multiple (x : RationalFiniteAdeleIntegralProduct) :
    integralFiniteAdeleModThree x = 0 ↔
      finiteAdeleIntegralMultiple 3 (rationalFiniteAdeleIntegralMap x) := by
  rw [integralFiniteAdeleModThree_eq_zero_iff]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨rationalFiniteAdeleIntegralMap y, ⟨y,rfl⟩, rfl⟩
  · rintro ⟨a,⟨y,rfl⟩,h⟩
    exact ⟨y, rationalFiniteAdeleIntegralMap_injective h⟩

end
end VasiuICM
