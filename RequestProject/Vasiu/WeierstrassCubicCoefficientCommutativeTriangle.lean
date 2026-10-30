import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientComposition

/-! Coefficient composition for an actual commutative scalar triangle. The
supplied curve equality records only the literal mapped equation; its proof
is irrelevant, and no geometric comparison is supplied. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

@[reassoc] theorem projectiveCoefficientMap_comp_of_comp_eq
    (W : WeierstrassCurve R) (f : R →+* S) (g : S →+* T) (k : R →+* T)
    (hk : g.comp f = k) (hcurve : (W.map f).map g = W.map k) :
    projectiveCoefficientMap (W.map f) g ≫ projectiveCoefficientMap W f =
      eqToHom (congrArg projectiveScheme hcurve) ≫ projectiveCoefficientMap W k := by
  cases hk
  exact projectiveCoefficientMap_comp W f g

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_comp_of_comp_eq
