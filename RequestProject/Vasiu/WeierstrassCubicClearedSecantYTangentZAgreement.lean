import RequestProject.Vasiu.WeierstrassCubicClearedCrossIdentities
import RequestProject.Vasiu.WeierstrassCubicClearedYZAgreement

/-! # Compatibility on the two mixed cleared Y/Z intersections

The source of each comparison is the actual product localization. Explicit
inverse witnesses from the checked cross identities supply maps into the
same-pair Y/Z overlap and the secant/tangent denominator overlap. Localization
uniqueness identifies their composites, and the accepted overlap equalities
then give equality of the two actual morphisms to the original cubic.

No coverage, domain, reducedness, or ellipticity hypothesis is used.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory

universe u

/- All generic localization operations are proved with abstract elements. -/
section AbstractLocalization

variable {B R : Type u} [CommRing B] [CommRing R]

private def mixedProductLeft (x y : B) :
    Localization.Away x →+* Localization.Away (x * y) :=
  IsLocalization.Away.awayToAwayRight x y

private def mixedProductRight (x y : B) :
    Localization.Away y →+* Localization.Away (x * y) :=
  IsLocalization.Away.awayToAwayLeft y x

private theorem mixedProductLeft_pair (x y b : B) :
    mixedProductLeft x y (algebraMap B (Localization.Away x) b) =
      algebraMap B (Localization.Away (x * y)) b :=
  IsLocalization.Away.awayToAwayRight_eq x y b

private theorem mixedProductRight_pair (x y b : B) :
    mixedProductRight x y (algebraMap B (Localization.Away y) b) =
      algebraMap B (Localization.Away (x * y)) b :=
  IsLocalization.Away.awayToAwayLeft_eq y x b

private theorem mixedInverse_image (f : B →+* R) (x : B)
    (i : Localization.Away x →+* R)
    (hi : ∀ b, i (algebraMap B (Localization.Away x) b) = f b) :
    f x * i (IsLocalization.Away.invSelf (S := Localization.Away x) x) = 1 := by
  have h := congrArg i (IsLocalization.Away.mul_invSelf (S := Localization.Away x) x)
  simpa only [map_mul, map_one, hi] using! h

private theorem mixedProduct_inverse (f : B →+* R) (x y : B) (s t : R)
    (hs : f x * s = 1) (ht : f y * t = 1) :
    f (x * y) * (s * t) = 1 := by
  rw [map_mul]
  calc
    f x * f y * (s * t) = (f x * s) * (f y * t) := by ring
    _ = 1 := by rw [hs, ht, mul_one]

private def mixedAwayLift (f : B →+* R) (x : B) (v : R)
    (hv : f x * v = 1) : Localization.Away x →+* R :=
  IsLocalization.Away.lift x (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)

private theorem mixedAwayLift_pair (f : B →+* R) (x : B) (v : R)
    (hv : f x * v = 1) (b : B) :
    mixedAwayLift f x v hv (algebraMap B (Localization.Away x) b) = f b :=
  IsLocalization.Away.lift_eq x (isUnit_iff_exists_inv.mpr ⟨v, hv⟩) b

private theorem mixedLocalization_comp
    {S T : Type u} [CommRing S] [CommRing T]
    [Algebra B S] [Algebra B T] [Algebra B R]
    (x : B) [loc : IsLocalization.Away x S]
    (i : S →+* T) (j : T →+* R) (k : S →+* R)
    (hi : ∀ b, i (algebraMap B S b) = algebraMap B T b)
    (hj : ∀ b, j (algebraMap B T b) = algebraMap B R b)
    (hk : ∀ b, k (algebraMap B S b) = algebraMap B R b) :
    j.comp i = k := by
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  apply RingHom.ext
  intro b
  change j (i (algebraMap B S b)) = k (algebraMap B S b)
  rw [hi, hj, hk]

private theorem mixedSpec_comp {S T : Type u} [CommRing S] [CommRing T]
    (i : B →+* S) (j : S →+* T) (k : B →+* T) (h : j.comp i = k) :
    Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.map (CommRingCat.ofHom k) := by
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (j.comp i)) = Spec.map (CommRingCat.ofHom k)
  rw [h]

end AbstractLocalization

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual mixed principal localization. -/
abbrev ClearedSecantYTangentZOverlapRing := Localization.Away (clearedSecantCoordinates W 1 * tangentDenominator W)

def clearedSecantYTangentZOverlapFromY : ClearedSecantYRing W →+* ClearedSecantYTangentZOverlapRing W :=
  mixedProductLeft (clearedSecantCoordinates W 1) (tangentDenominator W)

def clearedSecantYTangentZOverlapFromTangent : TangentNeighborhoodRing W →+* ClearedSecantYTangentZOverlapRing W :=
  mixedProductRight (clearedSecantCoordinates W 1) (tangentDenominator W)

theorem clearedSecantYTangentZOverlapFromY_pair (r : SecantPairRing W) :
    clearedSecantYTangentZOverlapFromY W (algebraMap (SecantPairRing W) (ClearedSecantYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYTangentZOverlapRing W) r :=
  mixedProductLeft_pair (clearedSecantCoordinates W 1) (tangentDenominator W) r

theorem clearedSecantYTangentZOverlapFromTangent_pair (r : SecantPairRing W) :
    clearedSecantYTangentZOverlapFromTangent W (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYTangentZOverlapRing W) r :=
  mixedProductRight_pair (clearedSecantCoordinates W 1) (tangentDenominator W) r

private abbrev clearedSecantYTangentZOverlapPairMap : SecantPairRing W →+* ClearedSecantYTangentZOverlapRing W :=
  algebraMap (SecantPairRing W) (ClearedSecantYTangentZOverlapRing W)

private def clearedSecantYTangentZOverlapInvY : ClearedSecantYTangentZOverlapRing W :=
  clearedSecantYTangentZOverlapFromY W (IsLocalization.Away.invSelf (S := ClearedSecantYRing W) (clearedSecantCoordinates W 1))

private def clearedSecantYTangentZOverlapInvOther : ClearedSecantYTangentZOverlapRing W :=
  clearedSecantYTangentZOverlapFromTangent W (IsLocalization.Away.invSelf (S := TangentNeighborhoodRing W) (tangentDenominator W))

private theorem clearedSecantYTangentZOverlapInvY_spec :
    clearedSecantYTangentZOverlapPairMap W (clearedSecantCoordinates W 1) * clearedSecantYTangentZOverlapInvY W = 1 :=
  mixedInverse_image (clearedSecantYTangentZOverlapPairMap W) (clearedSecantCoordinates W 1)
    (clearedSecantYTangentZOverlapFromY W) (clearedSecantYTangentZOverlapFromY_pair W)

private theorem clearedSecantYTangentZOverlapInvOther_spec :
    clearedSecantYTangentZOverlapPairMap W (tangentDenominator W) * clearedSecantYTangentZOverlapInvOther W = 1 :=
  mixedInverse_image (clearedSecantYTangentZOverlapPairMap W) (tangentDenominator W)
    (clearedSecantYTangentZOverlapFromTangent W) (clearedSecantYTangentZOverlapFromTangent_pair W)

/-- The missing denominator has the explicit inverse supplied by the cross minor. -/
def clearedSecantYTangentZOverlapInvSecant : ClearedSecantYTangentZOverlapRing W :=
  clearedSecantYTangentZOverlapPairMap W (secantDifference W) ^ 2 *
    clearedSecantYTangentZOverlapPairMap W (clearedTangentCoordinates W 1) * clearedSecantYTangentZOverlapInvY W * clearedSecantYTangentZOverlapInvOther W ^ 3

theorem clearedSecantYTangentZOverlapInvSecant_spec :
    clearedSecantYTangentZOverlapPairMap W (secantDifference W) * clearedSecantYTangentZOverlapInvSecant W = 1 :=
  (clearedSecantY_tangentZ_inverses W (clearedSecantYTangentZOverlapPairMap W)
    (clearedSecantYTangentZOverlapInvY W) (clearedSecantYTangentZOverlapInvOther W)
    (clearedSecantYTangentZOverlapInvY_spec W) (clearedSecantYTangentZOverlapInvOther_spec W)).1

/-- Restriction from the missing denominator chart, using the explicit inverse. -/
def clearedSecantYTangentZOverlapFromSecant : SecantRing W →+* ClearedSecantYTangentZOverlapRing W :=
  mixedAwayLift (clearedSecantYTangentZOverlapPairMap W) (secantDifference W)
    (clearedSecantYTangentZOverlapInvSecant W) (clearedSecantYTangentZOverlapInvSecant_spec W)

theorem clearedSecantYTangentZOverlapFromSecant_pair (r : SecantPairRing W) :
    clearedSecantYTangentZOverlapFromSecant W (algebraMap (SecantPairRing W) (SecantRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYTangentZOverlapRing W) r :=
  mixedAwayLift_pair (clearedSecantYTangentZOverlapPairMap W) (secantDifference W)
    (clearedSecantYTangentZOverlapInvSecant W) (clearedSecantYTangentZOverlapInvSecant_spec W) r

/-- Factor through the already accepted same-pair Y/Z overlap. -/
def clearedSecantYTangentZOverlapFromSecantYZ : ClearedSecantYZOverlapRing W →+* ClearedSecantYTangentZOverlapRing W :=
  mixedAwayLift (clearedSecantYTangentZOverlapPairMap W) (clearedSecantCoordinates W 1 * secantDifference W)
    (clearedSecantYTangentZOverlapInvY W * clearedSecantYTangentZOverlapInvSecant W)
    (mixedProduct_inverse (clearedSecantYTangentZOverlapPairMap W) (clearedSecantCoordinates W 1) (secantDifference W)
      (clearedSecantYTangentZOverlapInvY W) (clearedSecantYTangentZOverlapInvSecant W)
      (clearedSecantYTangentZOverlapInvY_spec W) (clearedSecantYTangentZOverlapInvSecant_spec W))

theorem clearedSecantYTangentZOverlapFromSecantYZ_pair (r : SecantPairRing W) :
    clearedSecantYTangentZOverlapFromSecantYZ W (algebraMap (SecantPairRing W) (ClearedSecantYZOverlapRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYTangentZOverlapRing W) r :=
  mixedAwayLift_pair _ _ _ _ r

/-- Factor through the already accepted denominator/denominator overlap. -/
def clearedSecantYTangentZOverlapFromDenominators : TangentSecantOverlapRing W →+* ClearedSecantYTangentZOverlapRing W :=
  mixedAwayLift (clearedSecantYTangentZOverlapPairMap W) (secantDifference W * tangentDenominator W)
    (clearedSecantYTangentZOverlapInvSecant W * clearedSecantYTangentZOverlapInvOther W)
    (mixedProduct_inverse (clearedSecantYTangentZOverlapPairMap W) (secantDifference W) (tangentDenominator W)
      (clearedSecantYTangentZOverlapInvSecant W) (clearedSecantYTangentZOverlapInvOther W)
      (clearedSecantYTangentZOverlapInvSecant_spec W) (clearedSecantYTangentZOverlapInvOther_spec W))

theorem clearedSecantYTangentZOverlapFromDenominators_pair (r : SecantPairRing W) :
    clearedSecantYTangentZOverlapFromDenominators W
        (algebraMap (SecantPairRing W) (TangentSecantOverlapRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYTangentZOverlapRing W) r :=
  mixedAwayLift_pair _ _ _ _ r

/-- Localization uniqueness identifies the indicated composite. -/
theorem clearedSecantYTangentZOverlapFromSecantYZ_comp_Y :
    (clearedSecantYTangentZOverlapFromSecantYZ W).comp (clearedSecantYZOverlapFromY W) = clearedSecantYTangentZOverlapFromY W :=
  mixedLocalization_comp (B := SecantPairRing W) (S := ClearedSecantYRing W)
    (clearedSecantCoordinates W 1) (loc := Localization.isLocalization)
    (clearedSecantYZOverlapFromY W) (clearedSecantYTangentZOverlapFromSecantYZ W) (clearedSecantYTangentZOverlapFromY W)
    (clearedSecantYZOverlapFromY_pair W) (clearedSecantYTangentZOverlapFromSecantYZ_pair W) (clearedSecantYTangentZOverlapFromY_pair W)

/-- Localization uniqueness identifies the indicated composite. -/
theorem clearedSecantYTangentZOverlapFromSecantYZ_comp_Secant :
    (clearedSecantYTangentZOverlapFromSecantYZ W).comp (clearedSecantYZOverlapFromSecant W) = clearedSecantYTangentZOverlapFromSecant W :=
  mixedLocalization_comp (B := SecantPairRing W) (S := SecantRing W)
    (secantDifference W) (loc := Localization.isLocalization)
    (clearedSecantYZOverlapFromSecant W) (clearedSecantYTangentZOverlapFromSecantYZ W) (clearedSecantYTangentZOverlapFromSecant W)
    (clearedSecantYZOverlapFromSecant_pair W) (clearedSecantYTangentZOverlapFromSecantYZ_pair W) (clearedSecantYTangentZOverlapFromSecant_pair W)

/-- Localization uniqueness identifies the indicated composite. -/
theorem clearedSecantYTangentZOverlapFromDenominators_comp_Secant :
    (clearedSecantYTangentZOverlapFromDenominators W).comp (tangentSecantOverlapFromSecant W) = clearedSecantYTangentZOverlapFromSecant W :=
  mixedLocalization_comp (B := SecantPairRing W) (S := SecantRing W)
    (secantDifference W) (loc := Localization.isLocalization)
    (tangentSecantOverlapFromSecant W) (clearedSecantYTangentZOverlapFromDenominators W) (clearedSecantYTangentZOverlapFromSecant W)
    (tangentSecantOverlapFromSecant_pair W) (clearedSecantYTangentZOverlapFromDenominators_pair W) (clearedSecantYTangentZOverlapFromSecant_pair W)

/-- Localization uniqueness identifies the indicated composite. -/
theorem clearedSecantYTangentZOverlapFromDenominators_comp_Tangent :
    (clearedSecantYTangentZOverlapFromDenominators W).comp (tangentSecantOverlapFromTangent W) = clearedSecantYTangentZOverlapFromTangent W :=
  mixedLocalization_comp (B := SecantPairRing W) (S := TangentNeighborhoodRing W)
    (tangentDenominator W) (loc := Localization.isLocalization)
    (tangentSecantOverlapFromTangent W) (clearedSecantYTangentZOverlapFromDenominators W) (clearedSecantYTangentZOverlapFromTangent W)
    (tangentSecantOverlapFromTangent_pair W) (clearedSecantYTangentZOverlapFromDenominators_pair W) (clearedSecantYTangentZOverlapFromTangent_pair W)

def clearedSecantYTangentZOverlapScheme : Scheme := Spec (CommRingCat.of (ClearedSecantYTangentZOverlapRing W))

def clearedSecantYTangentZOverlapToY : clearedSecantYTangentZOverlapScheme W ⟶ clearedSecantYScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYTangentZOverlapFromY W))

def clearedSecantYTangentZOverlapToTangent : clearedSecantYTangentZOverlapScheme W ⟶ tangentNeighborhoodScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYTangentZOverlapFromTangent W))

def clearedSecantYTangentZOverlapToSecant : clearedSecantYTangentZOverlapScheme W ⟶ secantScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYTangentZOverlapFromSecant W))

def clearedSecantYTangentZOverlapToSecantYZ : clearedSecantYTangentZOverlapScheme W ⟶ clearedSecantYZOverlapScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYTangentZOverlapFromSecantYZ W))

def clearedSecantYTangentZOverlapToDenominators : clearedSecantYTangentZOverlapScheme W ⟶ tangentSecantOverlapScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYTangentZOverlapFromDenominators W))

theorem clearedSecantYTangentZOverlapToSecantYZ_toY :
    clearedSecantYTangentZOverlapToSecantYZ W ≫ clearedSecantYZOverlapToY W = clearedSecantYTangentZOverlapToY W :=
  mixedSpec_comp (clearedSecantYZOverlapFromY W) (clearedSecantYTangentZOverlapFromSecantYZ W)
    (clearedSecantYTangentZOverlapFromY W) (clearedSecantYTangentZOverlapFromSecantYZ_comp_Y W)

theorem clearedSecantYTangentZOverlapToSecantYZ_toSecant :
    clearedSecantYTangentZOverlapToSecantYZ W ≫ clearedSecantYZOverlapToSecant W = clearedSecantYTangentZOverlapToSecant W :=
  mixedSpec_comp (clearedSecantYZOverlapFromSecant W) (clearedSecantYTangentZOverlapFromSecantYZ W)
    (clearedSecantYTangentZOverlapFromSecant W) (clearedSecantYTangentZOverlapFromSecantYZ_comp_Secant W)

theorem clearedSecantYTangentZOverlapToDenominators_toSecant :
    clearedSecantYTangentZOverlapToDenominators W ≫ tangentSecantOverlapToSecant W = clearedSecantYTangentZOverlapToSecant W :=
  mixedSpec_comp (tangentSecantOverlapFromSecant W) (clearedSecantYTangentZOverlapFromDenominators W)
    (clearedSecantYTangentZOverlapFromSecant W) (clearedSecantYTangentZOverlapFromDenominators_comp_Secant W)

theorem clearedSecantYTangentZOverlapToDenominators_toTangent :
    clearedSecantYTangentZOverlapToDenominators W ≫ tangentSecantOverlapToTangent W = clearedSecantYTangentZOverlapToTangent W :=
  mixedSpec_comp (tangentSecantOverlapFromTangent W) (clearedSecantYTangentZOverlapFromDenominators W)
    (clearedSecantYTangentZOverlapFromTangent W) (clearedSecantYTangentZOverlapFromDenominators_comp_Tangent W)

/-- Actual mixed-chart compatibility, with no equality or geometric hypothesis. -/
theorem clearedSecantYTangentZOverlap_sum :
    clearedSecantYTangentZOverlapToY W ≫ clearedSecantYSum W =
      clearedSecantYTangentZOverlapToTangent W ≫ tangentNeighborhoodSum W := by
  calc
    clearedSecantYTangentZOverlapToY W ≫ clearedSecantYSum W =
        clearedSecantYTangentZOverlapToSecantYZ W ≫ (clearedSecantYZOverlapToY W ≫ clearedSecantYSum W) := by
      rw [← Category.assoc, clearedSecantYTangentZOverlapToSecantYZ_toY]
    _ = clearedSecantYTangentZOverlapToSecantYZ W ≫ (clearedSecantYZOverlapToSecant W ≫ secantSum W) := by
      rw [clearedSecantYZOverlap_sum]
    _ = clearedSecantYTangentZOverlapToSecant W ≫ secantSum W := by
      rw [← Category.assoc, clearedSecantYTangentZOverlapToSecantYZ_toSecant]
    _ = clearedSecantYTangentZOverlapToDenominators W ≫
        (tangentSecantOverlapToSecant W ≫ secantSum W) := by
      rw [← Category.assoc, clearedSecantYTangentZOverlapToDenominators_toSecant]
    _ = clearedSecantYTangentZOverlapToDenominators W ≫
        (tangentSecantOverlapToTangent W ≫ tangentNeighborhoodSum W) := by
      rw [← tangentNeighborhoodSum_agrees_secantSum]
    _ = clearedSecantYTangentZOverlapToTangent W ≫ tangentNeighborhoodSum W := by
      rw [← Category.assoc, clearedSecantYTangentZOverlapToDenominators_toTangent]


end VasiuICM.WeierstrassCubic
