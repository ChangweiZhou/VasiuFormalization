import RequestProject.Vasiu.WeierstrassCubicChartAlgebra

/-!
# Coefficient maps on the actual homogeneous Weierstrass cubic

A coefficient homomorphism sends the defining cubic to the defining cubic of
the mapped equation. It therefore descends to the homogeneous coordinate rings
and preserves each degree by mapping homogeneous polynomial representatives.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial

universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

private theorem cubicIdeal_le_coefficient_comap :
    cubicIdeal W ≤ (cubicIdeal (W.map f)).comap (MvPolynomial.map f) := by
  rw [cubicIdeal, Ideal.span_le]
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  change MvPolynomial.map f W.toProjective.polynomial ∈ cubicIdeal (W.map f)
  rw [← WeierstrassCurve.Projective.map_polynomial]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Changing coefficients on the actual homogeneous cubic quotient. -/
def coordinateCoefficientMap : CoordinateRing W →+* CoordinateRing (W.map f) :=
  Ideal.quotientMap (cubicIdeal (W.map f)) (MvPolynomial.map f)
    (cubicIdeal_le_coefficient_comap W f)

@[simp] theorem coordinateCoefficientMap_quotientMap (p : PolynomialRing (A := A)) :
    coordinateCoefficientMap W f (quotientMap W p) =
      quotientMap (W.map f) (MvPolynomial.map f p) := by
  exact Ideal.quotientMap_mk

@[simp] theorem coordinateCoefficientMap_constant (a : A) :
    coordinateCoefficientMap W f (quotientMap W (C a)) =
      quotientMap (W.map f) (C (f a)) := by
  rw [coordinateCoefficientMap_quotientMap, MvPolynomial.map_C]

@[simp] theorem coordinateCoefficientMap_coord (i : Fin 3) :
    coordinateCoefficientMap W f (coord W i) = coord (W.map f) i := by
  simp only [coord, coordinateCoefficientMap_quotientMap, MvPolynomial.map_X]

@[simp] theorem coordinateCoefficientMap_z :
    coordinateCoefficientMap W f (z W) = z (W.map f) := by
  simp only [z, coordinateCoefficientMap_quotientMap, MvPolynomial.map_X]

/-- Homogeneous representatives retain their degree under a coefficient map. -/
theorem coordinateCoefficientMap_mem_degree {n : ℕ} {x : CoordinateRing W}
    (hx : x ∈ degree W n) :
    coordinateCoefficientMap W f x ∈ degree (W.map f) n := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr
    ⟨MvPolynomial.map f p, MvPolynomial.IsHomogeneous.map hp f,
      (coordinateCoefficientMap_quotientMap W f p).symm⟩

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.coordinateCoefficientMap
#print axioms VasiuICM.WeierstrassCubic.coordinateCoefficientMap_quotientMap
#print axioms VasiuICM.WeierstrassCubic.coordinateCoefficientMap_constant
#print axioms VasiuICM.WeierstrassCubic.coordinateCoefficientMap_coord
#print axioms VasiuICM.WeierstrassCubic.coordinateCoefficientMap_z
#print axioms VasiuICM.WeierstrassCubic.coordinateCoefficientMap_mem_degree
