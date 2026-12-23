import RequestProject.Vasiu.MarkedCoefficientBasisReceiver
import RequestProject.Vasiu.WeierstrassCubicCoefficientCommutativeTriangle

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.WeierstrassCubic
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- A coefficient rectangle with both literal composite equations retained. -/
theorem projectiveCoefficientMap_commutativeSquare (W : WeierstrassCurve A)
    (q : A →+* B) (f : A →+* C) (g : C →+* D) (k : B →+* D)
    (hc : g.comp f = k.comp q)
    (hcurve : (W.map f).map g = (W.map q).map k) :
    projectiveCoefficientMap (W.map f) g ≫ projectiveCoefficientMap W f =
      eqToHom (congrArg projectiveScheme hcurve) ≫
        projectiveCoefficientMap (W.map q) k ≫ projectiveCoefficientMap W q := by
  have hl := projectiveCoefficientMap_comp_of_comp_eq W f g (k.comp q) hc
    (hcurve.trans (W.map_map q k))
  have hr := projectiveCoefficientMap_comp W q k
  rw [hl, hr, ← Category.assoc, eqToHom_trans]

end VasiuICM.WeierstrassCubic
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open WeierstrassCubic
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- Same rectangle, expressed through the actual marked coefficient carrier
map used in the original stage construction. -/
theorem coefficientCarrierMap_commutativeSquare (P : MarkedPresentation A)
    (q : A →+* B) (Q : MarkedPresentation B) (hQ : P.map q = Q)
    (f : A →+* C) (g : C →+* D) (k : B →+* D)
    (hc : g.comp f = k.comp q)
    (hcurve : (P.curve.map f).map g = Q.curve.map k) :
    projectiveCoefficientMap (P.curve.map f) g ≫ projectiveCoefficientMap P.curve f =
      eqToHom (congrArg projectiveScheme hcurve) ≫
        projectiveCoefficientMap Q.curve k ≫ P.coefficientCarrierMap q Q hQ := by
  subst Q
  simpa only [coefficientCarrierMap, coefficientFamilyIsoOfEq, coefficientFamilyIso,
    Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    IsPullback.isoPullback_hom_fst, Category.assoc] using!
    projectiveCoefficientMap_commutativeSquare P.curve q f g k hc hcurve

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_commutativeSquare
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientCarrierMap_commutativeSquare
