import RequestProject.Vasiu.StandardModularLevelThreeMarkedGroupIsomorphism
import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldPoints

/-! # The actual point comparison associated to a marked coordinate change

The comparison is the constructed projective variable change after substituting
the equality of marked presentations. Its ordered level-three point has exactly
the original two marking sections. No carrier comparison or basis is assumed
on the target: its intrinsic basis proof is supplied by the point equivalence.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

open AlgebraicGeometry CategoryTheory WeierstrassCubic

universe u
variable {A : Type u} [CommRing A]

local instance markedDrinfeldComparison_separated
    (W : WeierstrassCurve A) [W.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  change IsSeparated (structureMorphism W)
  dsimp only [structureMorphism]
  infer_instance

/-- Actual points transported by the unique marked coordinate change. -/
def drinfeldPointsEquivOfChange (P Q : MarkedPresentation A)
    (C : WeierstrassCurve.VariableChange A) (h : P.variableChange C = Q)
    (n : ℕ) (B : Type u) [CommRing B] [Algebra A B] :
    (projectiveCommGroupScheme Q.curve).DrinfeldPoints (R := A) n B ≃
      (projectiveCommGroupScheme P.curve).DrinfeldPoints (R := A) n B := by
  subst Q
  exact variableChangeDrinfeldPointsEquiv P.curve C n B

/-- This is the literal postcomposition on the first section. -/
theorem drinfeldPointsEquivOfChange_first (P Q : MarkedPresentation A)
    (C : WeierstrassCurve.VariableChange A) (h : P.variableChange C = Q)
    (n : ℕ) {B : Type u} [CommRing B] [Algebra A B]
    (x : (projectiveCommGroupScheme Q.curve).DrinfeldPoints (R := A) n B) :
    (P.drinfeldPointsEquivOfChange Q C h n B x).1.1.1 =
      x.1.1.1 ≫ (P.projectiveIsoOfChange Q C h).hom := by
  subst Q
  simpa only [drinfeldPointsEquivOfChange, projectiveIsoOfChange,
    eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.id_comp,
    projectiveChangeIso] using!
      variableChangeDrinfeldPointsEquiv_fst P.curve C n x

/-- This is the literal postcomposition on the second section. -/
theorem drinfeldPointsEquivOfChange_second (P Q : MarkedPresentation A)
    (C : WeierstrassCurve.VariableChange A) (h : P.variableChange C = Q)
    (n : ℕ) {B : Type u} [CommRing B] [Algebra A B]
    (x : (projectiveCommGroupScheme Q.curve).DrinfeldPoints (R := A) n B) :
    (P.drinfeldPointsEquivOfChange Q C h n B x).1.2.1 =
      x.1.2.1 ≫ (P.projectiveIsoOfChange Q C h).hom := by
  subst Q
  simpa only [drinfeldPointsEquivOfChange, projectiveIsoOfChange,
    eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.id_comp,
    projectiveChangeIso] using!
      variableChangeDrinfeldPointsEquiv_snd P.curve C n x

/-- The constructed point comparison commutes with every scalar extension. -/
theorem drinfeldPointsEquivOfChange_map (P Q : MarkedPresentation A)
    (C : WeierstrassCurve.VariableChange A) (h : P.variableChange C = Q)
    (n : ℕ) {B D : Type u} [CommRing B] [Algebra A B]
    [CommRing D] [Algebra A D] (phi : B →ₐ[A] D)
    (x : (projectiveCommGroupScheme Q.curve).DrinfeldPoints (R := A) n B) :
    P.drinfeldPointsEquivOfChange Q C h n D
        ((projectiveCommGroupScheme Q.curve).drinfeldPointMap (R := A) n phi x) =
      (projectiveCommGroupScheme P.curve).drinfeldPointMap (R := A) n phi
        (P.drinfeldPointsEquivOfChange Q C h n B x) := by
  subst Q
  exact variableChangeDrinfeldPointsEquiv_map P.curve C n phi x

/-- The genuine transported three-basis has the original prescribed marking. -/
theorem drinfeldPointsEquivOfChange_marking (P Q : MarkedPresentation A)
    (C : WeierstrassCurve.VariableChange A) (h : P.variableChange C = Q)
    (b : (projectiveCommGroupScheme Q.curve).DrinfeldPoints (R := A) 3 A)
    (hfirst : b.1.1.1 = Q.firstSection)
    (hsecond : b.1.2.1 = Q.secondSection) :
    (P.drinfeldPointsEquivOfChange Q C h 3 A b).1.1.1 = P.firstSection ∧
      (P.drinfeldPointsEquivOfChange Q C h 3 A b).1.2.1 = P.secondSection := by
  constructor
  · rw [drinfeldPointsEquivOfChange_first, hfirst,
      firstSection_projectiveIsoOfChange]
  · rw [drinfeldPointsEquivOfChange_second, hsecond,
      secondSection_projectiveIsoOfChange]

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
