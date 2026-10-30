import RequestProject.Vasiu.WeierstrassCubicCoefficientMap

/-! Equality transport and composition for the actual homogeneous coefficient
rings. Curve equality is retained explicitly; no strict identification of
iterated coefficient changes is used. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

def coordinateCurveCast {U V : WeierstrassCurve C} (h : U = V) :
    CoordinateRing U ≃+* CoordinateRing V :=
  RingEquiv.cast (R := fun W : WeierstrassCurve C => CoordinateRing W) h

@[simp] theorem coordinateCurveCast_quotientMap {U V : WeierstrassCurve C}
    (h : U = V) (p : PolynomialRing (A := C)) :
    coordinateCurveCast h (quotientMap U p) = quotientMap V p := by
  cases h
  rfl

theorem coordinateCurveCast_mem_degree {U V : WeierstrassCurve C}
    (h : U = V) {d : ℕ} {x : CoordinateRing U} (hx : x ∈ degree U d) :
    coordinateCurveCast h x ∈ degree V d := by
  cases h
  exact hx

theorem coordinateCoefficientMap_comp_apply (W : WeierstrassCurve A)
    (f : A →+* B) (g : B →+* C) (x : CoordinateRing W) :
    coordinateCurveCast (W.map_map f g)
      (coordinateCoefficientMap (W.map f) g (coordinateCoefficientMap W f x)) =
        coordinateCoefficientMap W (g.comp f) x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change coordinateCurveCast (W.map_map f g)
    (coordinateCoefficientMap (W.map f) g
      (coordinateCoefficientMap W f (quotientMap W p))) =
    coordinateCoefficientMap W (g.comp f) (quotientMap W p)
  rw [coordinateCoefficientMap_quotientMap, coordinateCoefficientMap_quotientMap,
    coordinateCurveCast_quotientMap, coordinateCoefficientMap_quotientMap,
    MvPolynomial.map_map]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.coordinateCurveCast_quotientMap
#print axioms VasiuICM.WeierstrassCubic.coordinateCurveCast_mem_degree
#print axioms VasiuICM.WeierstrassCubic.coordinateCoefficientMap_comp_apply
