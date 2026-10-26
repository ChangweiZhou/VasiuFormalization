import RequestProject.Vasiu.PrincipalAugmentationDivisionRules
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual annihilator calculation on a regular Cartier diagonal.
Only t is assumed regular. No reducedness or regularity of tq is required. -/
noncomputable section
namespace VasiuICM

theorem regularDiagonal_quotient_annihilator
    {C : Type*} [CommRing C] (t q : C) (ht : t ∈ nonZeroDivisors C) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {t*q}) t}).annihilator =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {t*q}) q} := by
  let π := Ideal.Quotient.mk (Ideal.span {t*q})
  ext z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change π a ∈ (Submodule.span (C ⧸ Ideal.span {t*q}) {π t}).annihilator ↔
    π a ∈ Ideal.span {π q}
  rw [Submodule.mem_annihilator_span_singleton]
  change π a * π t = 0 ↔ π a ∈ Ideal.span {π q}
  constructor
  · intro h
    have ha : a*t ∈ Ideal.span {t*q} :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul π a t).trans h)
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp ha
    have he : t*(c*q) = t*a := by
      calc
        t*(c*q) = c*(t*q) := by ring
        _ = a*t := hc
        _ = t*a := mul_comm _ _
    have he' := regularParameter_mul_left_cancel ht he
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨π c,?_⟩
    rw [← map_mul, he']
  · intro h
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp h
    rw [← hc, mul_assoc, ← map_mul]
    have hz : π (q*t) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [mul_comm q t]
      exact Ideal.mem_span_singleton_self _
    rw [hz,mul_zero]

def regularDiagonalQuotientMap
    {C D : Type*} [CommRing C] [CommRing D]
    (μ : C →+* D) (t q : C) (hμ : μ t = 0) :
    (C ⧸ Ideal.span {t*q}) →+* D :=
  Ideal.Quotient.lift (Ideal.span {t*q}) μ (by
    change Ideal.span {t*q} ≤ RingHom.ker μ
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change μ (t*q) = 0
    rw [map_mul,hμ,zero_mul])

theorem regularDiagonal_quotient_annihilator_image
    {C D : Type*} [CommRing C] [CommRing D]
    (μ : C →+* D) (t q : C) (ht : t ∈ nonZeroDivisors C) (hμ : μ t = 0) :
    ((Ideal.span {Ideal.Quotient.mk (Ideal.span {t*q}) t}).annihilator).map
        (regularDiagonalQuotientMap μ t q hμ) = Ideal.span {μ q} := by
  rw [regularDiagonal_quotient_annihilator t q ht, Ideal.map_span, Set.image_singleton]
  rfl

end VasiuICM
#print axioms VasiuICM.regularDiagonal_quotient_annihilator
#print axioms VasiuICM.regularDiagonal_quotient_annihilator_image

