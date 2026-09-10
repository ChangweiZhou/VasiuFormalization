import RequestProject.Vasiu.StandardModularFineLevelThreeComponentCurve
import RequestProject.Vasiu.StandardModularFineLevelThreeComponentCurveGeneric
import RequestProject.Verified.GeometricallyConnectedPolynomialLocalization

/-!
# The first fine level-three component is geometrically connected over its base

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up`: the component of the fibre used there must remain
  connected after every extension of the base field.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, geometric-connectedness clause (recorded
  in this repository as
  `VasiuICM.Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`).

This module applies the general criterion of
`RequestProject/Verified/GeometricallyConnectedPolynomialLocalization.lean` to the
*actual* first cyclotomic component of the fine level-three base of this
repository, whose coordinate ring `F = R ⧸ firstIdeal` is identified in
`RequestProject/Vasiu/StandardModularFineLevelThreeComponentCurve.lean` with the
localization `CurveRing = Localization.Away denom` of `ℂ[X]` away from the
nonzero polynomial `denom`, by the algebra isomorphism `firstFactorEquiv`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace VasiuICM.StandardModularLevelThreeComponentCurve

/-- **The first fine level-three component is geometrically connected over its
base field.**

Informal source: the geometric-connectedness clause of Va3 6.2.3 and of the
proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`), for the actual component
`F = R ⧸ firstIdeal` of this repository.

The proof feeds the identification `firstFactorEquiv : F ≃ₐ CurveRing` with the
polynomial localization `CurveRing = Localization.Away denom` into the general
criterion `geometrically_connectedSpace_Spec_of_algEquiv_polynomialLocalization`:
for every field extension `L` of the base, `F ⊗ L` is a localization of `L[X]`,
hence a domain, hence has connected spectrum. -/
theorem firstFactor_geometricallyConnected :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ F))) :=
  VasiuICM.geometrically_connectedSpace_Spec_of_algEquiv_polynomialLocalization
    ℂ denom denom_ne_zero F CurveRing firstFactorEquiv

end VasiuICM.StandardModularLevelThreeComponentCurve

namespace VasiuICM.LevelThreeComponentCurveGeneric

open StandardModularLevelThreeComponentSplit

/-- **Every cyclotomic component of the fine level-three base is geometrically
connected over its base field.**

Informal source: the geometric-connectedness clause of Va3 6.2.3 and of the
proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`).  The statement is proved for an
arbitrary characteristic-zero base field `K` containing a primitive cube root
`w` of unity, hence for the arithmetically relevant bases as well as for `ℂ`. -/
theorem component_geometricallyConnected {K : Type} [Field K] [CharZero K]
    [Algebra ℚ K] {w : K} (hw : w ^ 2 + w + 1 = 0) :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K (Comp w)))) :=
  VasiuICM.geometrically_connectedSpace_Spec_of_algEquiv_polynomialLocalization
    K (denom w) (denom_ne_zero hw) (Comp w) (CurveRing w) (componentEquiv hw)

/-- **The second fine level-three component is geometrically connected over its
base field.**

Informal source: the geometric-connectedness clause of Va3 6.2.3 and of the
proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`), for the second component
`R ⧸ secondIdeal` — the scalar twist of the first one.

The proof uses the presentation `secondFactorEquiv` of that component as the
localization `Localization.Away (denom secondRoot)` of `ℂ[X]`. -/
theorem secondFactor_geometricallyConnected :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (R ⧸ secondIdeal)))) :=
  VasiuICM.geometrically_connectedSpace_Spec_of_algEquiv_polynomialLocalization
    ℂ (denom secondRoot) (denom_ne_zero secondRoot_relation) (R ⧸ secondIdeal)
    (CurveRing secondRoot) secondFactorEquiv

end VasiuICM.LevelThreeComponentCurveGeneric

end
