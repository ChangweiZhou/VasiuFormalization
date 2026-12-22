import RequestProject.Vasiu.StandardModularFineLevelThreeGroupScheme

/-!
# The cyclotomic component and its exchange by complex conjugation

The fine level-three base carries the primitive cube root of unity
`ζ = B / (B + C)` encoded by its defining relation `B³ = (B + C)³`; by
`levelPairing_basis` this is exactly the value of the `μ₃`-pairing on the two
ordered coordinate basis. This is the determinant pairing; the explicit
Miller calculation in `StandardModularFineLevelThreeWeilPairing` gives its
inverse on the ordered universal sections.

Every complex point `f` of the fine level-three scheme therefore has a
**cyclotomic component invariant** `complexComponent f = f ζ`, a primitive cube
root of unity in `ℂ`.  This module proves:

* `complexComponent_pow_three`, `complexComponent_ne_one`,
  `complexComponent_cyclotomic`: the invariant is a primitive cube root of unity,
  so it takes exactly the two values `ω` and `ω²`;
* `complexComponent_conj`: precomposing with complex conjugation squares the
  invariant, and `complexComponent_conj_ne`: it changes it;
* `exists_two_complexPoints_component_ne`: both values occur.

So the complex points of the fixed fine level-three scheme fall into two
nonempty classes according to the determinant-pairing label of the basis, and
the nontrivial element of `Gal(ℚ(ζ₃)/ℚ)`, realized on `ℂ`-points as complex
conjugation, exchanges those two classes.  This is the exchange of the two
cyclotomic labels by Galois. Geometric connectedness of each class is not
proved here.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

/-- The cyclotomic component invariant of a complex point: the value of the
`μ₃`-pairing of the two universal level-three sections at that point. -/
def complexComponent (f : CoordinateRing →+* ℂ) : ℂ := f zeta

theorem complexComponent_eq_pairing (f : CoordinateRing →+* ℂ) :
    complexComponent f = f (levelPairing (1, 0) (0, 1)) := by
  rw [levelPairing_basis]
  rfl

theorem complexComponent_pow_three (f : CoordinateRing →+* ℂ) :
    complexComponent f ^ 3 = 1 := by
  have h := congrArg f zeta_pow_three
  simpa only [map_pow, map_one] using! h

theorem complexComponent_ne_one (f : CoordinateRing →+* ℂ) :
    complexComponent f ≠ 1 := by
  intro h
  have hu : IsUnit (f (zeta - 1)) := zeta_sub_one_isUnit.map f
  have hz : f (zeta - 1) = 0 := by
    rw [map_sub, map_one]
    show complexComponent f - 1 = 0
    rw [h, sub_self]
  exact hu.ne_zero hz

theorem complexComponent_cyclotomic (f : CoordinateRing →+* ℂ) :
    complexComponent f ^ 2 + complexComponent f + 1 = 0 := by
  have h := congrArg f zeta_cyclotomic
  simpa only [map_add, map_pow, map_one, map_zero] using! h

theorem complexComponent_im_ne_zero (f : CoordinateRing →+* ℂ) :
    (complexComponent f).im ≠ 0 := by
  intro him
  have hq := complexComponent_cyclotomic f
  rw [pow_two] at hq
  have hre := congrArg Complex.re hq
  simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at hre
  rw [him] at hre
  nlinarith [sq_nonneg (2 * (complexComponent f).re + 1)]

/-- Complex conjugation changes the cyclotomic component of a complex point. -/
theorem complexComponent_conj_ne (f : CoordinateRing →+* ℂ) :
    complexComponent ((starRingEnd ℂ).comp f) ≠ complexComponent f := by
  intro h
  have h' : (starRingEnd ℂ) (complexComponent f) = complexComponent f := h
  have him : (complexComponent f).im = 0 := by
    have := congrArg Complex.im h'
    simp only [Complex.conj_im] at this
    linarith
  exact complexComponent_im_ne_zero f him

/-- **Complex conjugation squares the cyclotomic component**, i.e. exchanges the
two primitive cube roots of unity used as cyclotomic labels. -/
theorem complexComponent_conj (f : CoordinateRing →+* ℂ) :
    complexComponent ((starRingEnd ℂ).comp f) = complexComponent f ^ 2 := by
  set z := complexComponent f with hz
  have hzz : complexComponent ((starRingEnd ℂ).comp f) = (starRingEnd ℂ) z := rfl
  have hq : z ^ 2 + z + 1 = 0 := complexComponent_cyclotomic f
  have hqc : ((starRingEnd ℂ) z) ^ 2 + (starRingEnd ℂ) z + 1 = 0 := by
    have := complexComponent_cyclotomic ((starRingEnd ℂ).comp f)
    rw [hzz] at this
    exact this
  have hne : (starRingEnd ℂ) z - z ≠ 0 := by
    intro hcon
    exact complexComponent_conj_ne f (by rw [hzz]; linear_combination hcon)
  have hfac : ((starRingEnd ℂ) z - z) * ((starRingEnd ℂ) z + 1 + z) = 0 := by
    linear_combination hqc - hq
  have hsum : (starRingEnd ℂ) z + 1 + z = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hne
    · exact h
  rw [hzz]
  linear_combination hsum - hq

/-- Both cyclotomic labels are realized by complex points: there are
complex points of the fine level-three scheme with different cyclotomic
components. -/
theorem exists_two_complexPoints_component_ne :
    ∃ f g : CoordinateRing →+* ℂ, complexComponent f ≠ complexComponent g :=
  ⟨(starRingEnd ℂ).comp coordinateEval, coordinateEval,
    complexComponent_conj_ne coordinateEval⟩

end

end StandardModularFineLevelThreeScheme
end VasiuICM
