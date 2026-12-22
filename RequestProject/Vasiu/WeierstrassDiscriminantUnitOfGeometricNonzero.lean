import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Maximal

/-! Detection of units by algebraically closed residue fields, including
the zero ring. No reducedness or perfection hypothesis is introduced. -/
noncomputable section
universe u
namespace VasiuICM
variable {R : Type u} [CommRing R]

theorem isUnit_of_nonzero_in_all_algebraicallyClosed_fields
    (r : R)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (f : R →+* K), f r ≠ 0) :
    IsUnit r := by
  by_contra hr
  obtain ⟨m,hm,hsub⟩ := Ideal.exists_le_maximal (Ideal.span {r})
    (Ideal.span_singleton_ne_top hr)
  letI : m.IsMaximal := hm
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  let f : R →+* K := (algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m)
  have hrm : r ∈ m := hsub (Ideal.subset_span (Set.mem_singleton r))
  have hz : Ideal.Quotient.mk m r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrm
  apply h K f
  change algebraMap (R ⧸ m) K (Ideal.Quotient.mk m r) = 0
  rw [hz,map_zero]

theorem weierstrass_discriminant_isUnit_of_geometric_nonzero
    (W : WeierstrassCurve R)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (f : R →+* K), (W.map f).Δ ≠ 0) :
    IsUnit W.Δ := by
  apply isUnit_of_nonzero_in_all_algebraicallyClosed_fields
  intro K _ _ f
  simpa only [WeierstrassCurve.map_Δ] using! h K f

end VasiuICM
#print axioms VasiuICM.isUnit_of_nonzero_in_all_algebraicallyClosed_fields
#print axioms VasiuICM.weierstrass_discriminant_isUnit_of_geometric_nonzero
