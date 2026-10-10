import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLevel
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleTransitionPoints

/-! # The tower of actual fibres with the original prescribed marking

The transition maps reuse the original finite packages and actual section
scaling. Their action on all algebra-valued fibre points, identities, and
composition follow from the already proved compatible-fibre construction.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

variable (R : Type) [CommRing R]
local notation "G" => AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R)

local instance : SmoothOfRelativeDimension 1 (G).hom :=
  projectiveCurveToBase_smoothOfRelativeDimension R

local instance (i : UnitDrinfeldLevel R) : Etale ((G).torsion i.val).hom :=
  universalAbelianScheme_torsion_etale R i.val i.isUnit

local instance : Etale ((G).torsion 3).hom :=
  universalAbelianScheme_torsion_etale R 3 (coordinateThree_isUnit R)

/-- Actual section scaling preserves the original prescribed level-three marking. -/
def lower {i j : Level R} (hij : i ≤ j)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    (x : Points R j T) : Points R i T :=
  (G).compatibleDrinfeldPointLower (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    i.2 hij (distinguishedDrinfeldPoint R) x

theorem lower_self (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R i T) :
    lower R (le_refl i) x = x :=
  (G).compatibleDrinfeldPointLower_self (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) x

theorem lower_comp {i j k : Level R} (hij : i ≤ j) (hjk : j ≤ k)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R k T) :
    lower R (hij.trans hjk) x = lower R hij (lower R hjk x) :=
  (G).compatibleDrinfeldPointLower_comp (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    k.1.two_le i.2 hij hjk (distinguishedDrinfeldPoint R) x

theorem lower_map {i j : Level R} (hij : i ≤ j)
    {T T' : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    [CommRing T'] [Algebra (CoordinateRing R) T']
    (φ : T →ₐ[CoordinateRing R] T') (x : Points R j T) :
    lower R hij (pointMap R j φ x) = pointMap R i φ (lower R hij x) :=
  (G).compatibleDrinfeldPointLower_map (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    i.2 hij (distinguishedDrinfeldPoint R) φ x

/-- The actual pullback-fibre transition induced by the original level-forgetting map. -/
def transition {i j : Level R} (hij : i ≤ j) : fibre R j ⟶ fibre R i :=
  (G).drinfeldCompatibleLevelTransition (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    i.2 hij (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1)
    (universalDrinfeldPackage R i.1) (universalDrinfeldPackage R j.1)

@[reassoc (attr := simp)] theorem transition_upper {i j : Level R} (hij : i ≤ j) :
    transition R hij ≫ upper R i =
      upper R j ≫ (universalDrinfeldTower R).transition (show i.1 ≤ j.1 from hij) :=
  (G).drinfeldCompatibleLevelTransition_upper (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    i.2 hij (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1)
    (universalDrinfeldPackage R i.1) (universalDrinfeldPackage R j.1)

@[reassoc (attr := simp)] theorem transition_over {i j : Level R} (hij : i ≤ j) :
    transition R hij ≫ struct R i = struct R j :=
  (G).drinfeldCompatibleLevelTransition_over (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    i.2 hij (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1)
    (universalDrinfeldPackage R i.1) (universalDrinfeldPackage R j.1)

@[simp] theorem transition_self (i : Level R) : transition R (le_refl i) = 𝟙 _ :=
  (G).drinfeldCompatibleLevelTransition_self (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1)

@[reassoc] theorem transition_comp {i j k : Level R} (hij : i ≤ j) (hjk : j ≤ k) :
    transition R hjk ≫ transition R hij = transition R (hij.trans hjk) :=
  (G).drinfeldCompatibleLevelTransition_comp (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    k.1.two_le i.2 hij hjk (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1)
    (universalDrinfeldPackage R j.1) (universalDrinfeldPackage R k.1)

/-- Every geometric fibre transition acts by the specified scaling of actual bases. -/
theorem pointEquiv_lower {i j : Level R} (hij : i ≤ j)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R j T) :
    (pointEquiv R i T (lower R hij x)).1 =
      (pointEquiv R j T x).1 ≫ transition R hij :=
  (G).compatibleDrinfeldPointToFibre_lower (by decide : 2 ≤ 3) i.1.two_le j.1.two_le
    i.2 hij (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1)
    (universalDrinfeldPackage R i.1) (universalDrinfeldPackage R j.1) x

/-- The compatible fibres form an actual scheme-valued inverse system. -/
def diagram : (Level R)ᵒᵖ ⥤ Scheme where
  obj i := fibre R i.unop
  map f := transition R (leOfHom f.unop)
  map_id i := transition_self R i.unop
  map_comp f g := (transition_comp R (leOfHom g.unop) (leOfHom f.unop)).symm

end VasiuICM.StandardModularDistinguishedCompatible
