import RequestProject.Vasiu.UniversalPrescribedRingDiagram
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Opposites

/-! Actual affine inverse limit: Spec of the native commutative-ring colimit
of the literal prescribed-level rings. The universal property is produced by
Spec preserving limits, then the identity-on-stages diagram comparison.
No supplied limit package, limit smoothness, or extension property is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedThreePowerLimitRing : CommRingCat :=
  colimit (prescribedThreePowerRingDiagram R)

def prescribedThreePowerLimitScheme : Scheme := Spec (prescribedThreePowerLimitRing R)

def prescribedThreePowerRawLimitCone : Cone ((prescribedThreePowerRingDiagram R).op ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCone (colimit.cocone (prescribedThreePowerRingDiagram R)).op

def prescribedThreePowerLimitCone : Cone (prescribedThreePowerDiagram R) :=
  (Cones.postcompose (prescribedThreePowerSpecComparisonIso R).inv).obj
    (prescribedThreePowerRawLimitCone R)

def prescribedThreePowerLimitCone_isLimit : IsLimit (prescribedThreePowerLimitCone R) :=
  (IsLimit.postcomposeInvEquiv (prescribedThreePowerSpecComparisonIso R)
    (prescribedThreePowerRawLimitCone R)).symm
    (isLimitOfPreserves Scheme.Spec (colimit.isColimit (prescribedThreePowerRingDiagram R)).op)

theorem prescribedThreePowerLimitCone_pt :
    (prescribedThreePowerLimitCone R).pt = prescribedThreePowerLimitScheme R := rfl

instance prescribedThreePowerLimitScheme_isAffine : IsAffine (prescribedThreePowerLimitScheme R) :=
  inferInstanceAs (IsAffine (Spec (prescribedThreePowerLimitRing R)))

def prescribedThreePowerLimitProjection (r : ℕ) : prescribedThreePowerLimitScheme R ⟶
    Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier) :=
  Spec.map (colimit.ι (prescribedThreePowerRingDiagram R) r)

theorem prescribedThreePowerLimitCone_projection (r : ℕ) :
    (prescribedThreePowerLimitCone R).π.app (op r) = prescribedThreePowerLimitProjection R r := by
  change Spec.map (colimit.ι (prescribedThreePowerRingDiagram R) r) ≫
    (prescribedThreePowerSpecComparisonIso R).inv.app (op r) = _
  rw [prescribedThreePowerSpecComparisonIso_inv_app]
  change Spec.map (colimit.ι (prescribedThreePowerRingDiagram R) r) ≫
    𝟙 (Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier)) =
      Spec.map (colimit.ι (prescribedThreePowerRingDiagram R) r)
  exact Category.comp_id _

theorem prescribedThreePowerLimitProjection_compat {i j : ℕ} (h : i ≤ j) :
    prescribedThreePowerLimitProjection R j ≫ prescribedThreePowerTransitionLE R h =
      prescribedThreePowerLimitProjection R i := by
  have hh := (prescribedThreePowerLimitCone R).w (homOfLE h).op
  simpa only [prescribedThreePowerLimitCone_projection] using! hh

def prescribedThreePowerLimitBase : prescribedThreePowerLimitScheme R ⟶
    Spec (CommRingCat.of (CoordinateRing R)) :=
  prescribedThreePowerLimitProjection R 0 ≫ (prescribedThreePowerAlgebra R 0).baseMap

theorem prescribedThreePowerLimitProjection_over (r : ℕ) :
    prescribedThreePowerLimitProjection R r ≫ (prescribedThreePowerAlgebra R r).baseMap =
      prescribedThreePowerLimitBase R := by
  rw [← prescribedThreePowerTransitionLE_over R (Nat.zero_le r),← Category.assoc,
    prescribedThreePowerLimitProjection_compat]
  rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerLimitCone_isLimit
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerLimitCone_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerLimitProjection_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerLimitProjection_over
