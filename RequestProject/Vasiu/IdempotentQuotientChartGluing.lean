import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Algebra.Prod

namespace VasiuICM
namespace IdempotentQuotientChartGluing

variable {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A]

abbrev LeftFactor (e : R) := R ⧸ Ideal.span {1 - e}
abbrev RightFactor (e : R) := R ⧸ Ideal.span {e}

noncomputable def decomposition (e : R) (he : IsIdempotentElem e) :
    R ≃ₐ[k] LeftFactor e × RightFactor e :=
  AlgEquiv.prodQuotientOfIsIdempotentElem k he.one_sub he
    (sub_add_cancel 1 e) he.one_sub_mul_self

@[simp] theorem left_one_sub (e : R) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) (1 - e) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

@[simp] theorem left_e (e : R) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1 := by
  have h := left_one_sub e
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm

@[simp] theorem right_e (e : R) :
    Ideal.Quotient.mk (Ideal.span {e}) e = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- The selector unit supplies the actual unit required in the U chart. -/
theorem left_chart_isUnit (e U V : R)
    (hW : IsUnit (e * U + (1 - e) * V)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {1 - e}) U) := by
  have h := hW.map (Ideal.Quotient.mk (Ideal.span {1 - e}))
  simpa only [map_add, map_mul, left_e, left_one_sub, one_mul, zero_mul,
    add_zero] using h

/-- The complementary factor supplies the actual unit required in the V chart. -/
theorem right_chart_isUnit (e U V : R)
    (hW : IsUnit (e * U + (1 - e) * V)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {e}) V) := by
  have h := hW.map (Ideal.Quotient.mk (Ideal.span {e}))
  simpa only [map_add, map_mul, map_sub, map_one, right_e, sub_zero, one_mul,
    zero_mul, zero_add] using h

/-- Glue genuine coordinate-algebra points in the two complementary factors. -/
noncomputable def glue (e : R) (he : IsIdempotentElem e)
    (p : A →ₐ[k] LeftFactor e) (q : A →ₐ[k] RightFactor e) : A →ₐ[k] R :=
  (decomposition e he).symm.toAlgHom.comp (p.prod q)

@[simp] theorem glue_left (e : R) (he : IsIdempotentElem e)
    (p : A →ₐ[k] LeftFactor e) (q : A →ₐ[k] RightFactor e) (x : A) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) (glue e he p q x) = p x := by
  have h := congrArg Prod.fst ((decomposition (k := k) e he).apply_symm_apply (p x, q x))
  exact h

@[simp] theorem glue_right (e : R) (he : IsIdempotentElem e)
    (p : A →ₐ[k] LeftFactor e) (q : A →ₐ[k] RightFactor e) (x : A) :
    Ideal.Quotient.mk (Ideal.span {e}) (glue e he p q x) = q x := by
  have h := congrArg Prod.snd ((decomposition (k := k) e he).apply_symm_apply (p x, q x))
  exact h

/-- Component readbacks detect equality of actual R-valued coordinate points. -/
theorem point_ext (e : R) (he : IsIdempotentElem e) (f g : A →ₐ[k] R)
    (hl : ∀ x, Ideal.Quotient.mk (Ideal.span {1 - e}) (f x) =
      Ideal.Quotient.mk (Ideal.span {1 - e}) (g x))
    (hr : ∀ x, Ideal.Quotient.mk (Ideal.span {e}) (f x) =
      Ideal.Quotient.mk (Ideal.span {e}) (g x)) : f = g := by
  ext x
  apply (decomposition (k := k) e he).injective
  exact Prod.ext (hl x) (hr x)

#print axioms decomposition
#print axioms left_chart_isUnit
#print axioms right_chart_isUnit
#print axioms glue
#print axioms glue_left
#print axioms glue_right
#print axioms point_ext

end IdempotentQuotientChartGluing
end VasiuICM
