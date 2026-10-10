import RequestProject.Vasiu.StandardModularDistinguishedDrinfeldPoint
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTower
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleTower

/-! # The actual finite-level fibre over the prescribed original marking

The original universal curve and its finite representing packages are retained.
At each invertible level divisible by three, the fibre fixes the reduction of
the upper basis to the literal sections `(0,0)` and `(C,B+C)`. No base basis,
representing package, or comparison map is an input to this construction.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

variable (R : Type) [CommRing R]

/-- The existing invertible levels which refine the prescribed level three. -/
abbrev Level := {i : UnitDrinfeldLevel R // 3 ∣ i.val}

/-- Three is invertible in the original coefficient ring by its defining relation. -/
def baseLevel : Level R :=
  ⟨⟨3, by decide, coordinateThree_isUnit R⟩, dvd_refl 3⟩

local notation "G" => AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R)

local instance : SmoothOfRelativeDimension 1 (G).hom :=
  projectiveCurveToBase_smoothOfRelativeDimension R

local instance (i : UnitDrinfeldLevel R) : Etale ((G).torsion i.val).hom :=
  universalAbelianScheme_torsion_etale R i.val i.isUnit

local instance : Etale ((G).torsion 3).hom :=
  universalAbelianScheme_torsion_etale R 3 (coordinateThree_isUnit R)

/-- Genuine upper bases whose actual reduction is the original prescribed marking. -/
abbrev Points (i : Level R) (T : Type) [CommRing T] [Algebra (CoordinateRing R) T] :=
  (G).CompatibleDrinfeldPoints (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) T

/-- The classifying section of the proved original basis, using the existing package. -/
def markingSection : Spec (CommRingCat.of (CoordinateRing R)) ⟶
    Spec (CommRingCat.of (universalDrinfeldPackage R (baseLevel R).1).B₀) :=
  (G).drinfeldBasisSection (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1)

/-- The original level-forgetting morphism to the level-three package. -/
def forgetToThree (i : Level R) :
    Spec (CommRingCat.of (universalDrinfeldPackage R i.1).B₀) ⟶
      Spec (CommRingCat.of (universalDrinfeldPackage R (baseLevel R).1).B₀) :=
  (G).drinfeldLevelForgetScheme (by decide : 2 ≤ 3) i.1.two_le i.2
    (universalJInvariant R) (universalDrinfeldPackage R (baseLevel R).1)
    (universalDrinfeldPackage R i.1)

/-- This is the transition of the already constructed unrestricted tower. -/
theorem forgetToThree_eq_transition (i : Level R) :
    forgetToThree R i = (universalDrinfeldTower R).transition
      (show (baseLevel R).1 ≤ i.1 from i.2) := rfl

/-- The actual scheme-theoretic fibre over the original distinguished marking. -/
def fibre (i : Level R) : Scheme :=
  (G).DrinfeldCompatibleLevel (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1)

theorem fibre_eq_pullback (i : Level R) :
    fibre R i = pullback (forgetToThree R i) (markingSection R) := rfl

def upper (i : Level R) :
    fibre R i ⟶ Spec (CommRingCat.of (universalDrinfeldPackage R i.1).B₀) :=
  (G).drinfeldCompatibleLevelUpper (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1)

def struct (i : Level R) : fibre R i ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  (G).drinfeldCompatibleLevelStruct (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1)

@[reassoc] theorem fibre_condition (i : Level R) :
    upper R i ≫ forgetToThree R i = struct R i ≫ markingSection R :=
  pullback.condition

/-- Finiteness is inherited from the existing finite-level transition. -/
instance struct_finite (i : Level R) : IsFinite (struct R i) := by
  haveI : IsFinite (forgetToThree R i) := by
    rw [forgetToThree_eq_transition]
    exact universalDrinfeldTower_transition_finite R i.2
  change IsFinite (pullback.snd (forgetToThree R i) (markingSection R))
  infer_instance

/-- All scheme points of the actual fibre over the specified coefficient map. -/
abbrev FibrePoints (i : Level R) (T : Type) [CommRing T] [Algebra (CoordinateRing R) T] :=
  SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
    (struct R i)

/-- Classification of the fibre by genuine bases with the prescribed reduction. -/
def pointEquiv (i : Level R) (T : Type) [CommRing T] [Algebra (CoordinateRing R) T] :
    Points R i T ≃ FibrePoints R i T :=
  (G).compatibleDrinfeldPointFibreEquiv (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1) T

/-- Equality of the lowered basis is exactly the two literal section equations. -/
theorem prescribedReduction_iff (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    (x : (G).DrinfeldPoints i.1.val T) :
    (G).drinfeldPointLower (by decide : 2 ≤ 3) i.1.two_le i.2 x =
        (G).drinfeldPointMap 3 (Algebra.ofId (CoordinateRing R) T)
          (distinguishedDrinfeldPoint R) ↔
      ((G).toAnthropicRelativeGroupLaw.nsmul _ (i.1.val / 3) x.1.1).1 =
          Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
            (firstDistinguishedSection R).1 ∧
        ((G).toAnthropicRelativeGroupLaw.nsmul _ (i.1.val / 3) x.1.2).1 =
          Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
            (secondDistinguishedSection R).1 := by
  constructor
  · intro h
    exact ⟨congrArg (fun y : (G).DrinfeldPoints 3 T => y.1.1.1) h,
      congrArg (fun y : (G).DrinfeldPoints 3 T => y.1.2.1) h⟩
  · rintro ⟨hP, hQ⟩
    exact (G).drinfeldPoint_ext 3 hP hQ

/-- The first upper section scales to the original `(0,0)` section. -/
theorem point_first (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R i T) :
    ((G).toAnthropicRelativeGroupLaw.nsmul _ (i.1.val / 3) x.1.1.1).1 =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
        (firstDistinguishedSection R).1 :=
  ((prescribedReduction_iff R i x.1).mp x.2).1

/-- The second upper section scales to the original `(C,B+C)` section. -/
theorem point_second (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R i T) :
    ((G).toAnthropicRelativeGroupLaw.nsmul _ (i.1.val / 3) x.1.1.2).1 =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
        (secondDistinguishedSection R).1 :=
  ((prescribedReduction_iff R i x.1).mp x.2).2

/-- At level three the point is forced to be the prescribed marking after base change. -/
theorem point_base_eq {T : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    (x : Points R (baseLevel R) T) :
    x.1 = (G).drinfeldPointMap 3 (Algebra.ofId (CoordinateRing R) T)
      (distinguishedDrinfeldPoint R) :=
  (G).compatibleDrinfeldPoint_base_eq (by decide : 2 ≤ 3) (distinguishedDrinfeldPoint R) x

/-- Scalar extension of compatible genuine bases. -/
def pointMap (i : Level R)
    {T T' : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    [CommRing T'] [Algebra (CoordinateRing R) T']
    (φ : T →ₐ[CoordinateRing R] T') (x : Points R i T) : Points R i T' :=
  (G).compatibleDrinfeldPointMap (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) φ x

/-- The classification equivalence is natural in every test algebra. -/
theorem pointEquiv_natural (i : Level R)
    {T T' : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    [CommRing T'] [Algebra (CoordinateRing R) T']
    (φ : T →ₐ[CoordinateRing R] T') (x : Points R i T) :
    (pointEquiv R i T' (pointMap R i φ x)).1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pointEquiv R i T x).1 :=
  (G).compatibleDrinfeldPointToFibre_natural (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1) φ x

end VasiuICM.StandardModularDistinguishedCompatible
