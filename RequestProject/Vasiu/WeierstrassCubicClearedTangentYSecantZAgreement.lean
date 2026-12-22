import RequestProject.Vasiu.WeierstrassCubicClearedTangentYSecantZBasic
import RequestProject.Vasiu.WeierstrassCubicClearedCrossIdentities
import RequestProject.Vasiu.WeierstrassCubicClearedYZTangentChosenPushout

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

/- W-parameterized lifting preserves the abstract source-ring shape. -/
section WBaseLift
variable {R : Type u} [CommRing R]

private def mixedWAwayLift (f : SecantPairRing W →+* R)
    (x : SecantPairRing W) (v : R) (hv : f x * v = 1) :
    Localization.Away x →+* R :=
  mixedAwayLift f x v hv

private theorem mixedWAwayLift_pair (f : SecantPairRing W →+* R)
    (x : SecantPairRing W) (v : R) (hv : f x * v = 1) (r : SecantPairRing W) :
    mixedWAwayLift W f x v hv
      (algebraMap (SecantPairRing W) (Localization.Away x) r) = f r :=
  mixedAwayLift_pair f x v hv r

private abbrev mixedWProductSource (P : Fin 3 → SecantPairRing W)
    (d : SecantPairRing W) := Localization.Away (P 1 * d)

private def mixedWProductLift (f : SecantPairRing W →+* R)
    (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W)
    (v : R) (hv : f (P 1 * d) * v = 1) :
    mixedWProductSource W P d →+* R :=
  mixedWAwayLift W f (P 1 * d) v hv

private theorem mixedWProductLift_pair (f : SecantPairRing W →+* R)
    (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W)
    (v : R) (hv : f (P 1 * d) * v = 1) (r : SecantPairRing W) :
    mixedWProductLift W f P d v hv
      (algebraMap (SecantPairRing W) (mixedWProductSource W P d) r) = f r :=
  mixedWAwayLift_pair W f (P 1 * d) v hv r

end WBaseLift

private abbrev clearedTangentYSecantZOverlapPairMap : SecantPairRing W →+* ClearedTangentYSecantZOverlapRing W :=
  algebraMap (SecantPairRing W) (ClearedTangentYSecantZOverlapRing W)

private def clearedTangentYSecantZOverlapInvY : ClearedTangentYSecantZOverlapRing W :=
  clearedTangentYSecantZOverlapFromY W (IsLocalization.Away.invSelf (S := ClearedTangentYRing W) (clearedTangentCoordinates W 1))

private def clearedTangentYSecantZOverlapInvOther : ClearedTangentYSecantZOverlapRing W :=
  clearedTangentYSecantZOverlapFromSecant W (IsLocalization.Away.invSelf (S := SecantRing W) (secantDifference W))

private theorem clearedTangentYSecantZOverlapInvY_spec :
    clearedTangentYSecantZOverlapPairMap W (clearedTangentCoordinates W 1) * clearedTangentYSecantZOverlapInvY W = 1 :=
  mixedInverse_image (clearedTangentYSecantZOverlapPairMap W) (clearedTangentCoordinates W 1)
    (clearedTangentYSecantZOverlapFromY W) (clearedTangentYSecantZOverlapFromY_pair W)

private theorem clearedTangentYSecantZOverlapInvOther_spec :
    clearedTangentYSecantZOverlapPairMap W (secantDifference W) * clearedTangentYSecantZOverlapInvOther W = 1 :=
  mixedInverse_image (clearedTangentYSecantZOverlapPairMap W) (secantDifference W)
    (clearedTangentYSecantZOverlapFromSecant W) (clearedTangentYSecantZOverlapFromSecant_pair W)

/-- The missing denominator has the explicit inverse supplied by the cross minor. -/
def clearedTangentYSecantZOverlapInvTangent : ClearedTangentYSecantZOverlapRing W :=
  clearedTangentYSecantZOverlapPairMap W (tangentDenominator W) ^ 2 *
    clearedTangentYSecantZOverlapPairMap W (clearedSecantCoordinates W 1) * clearedTangentYSecantZOverlapInvY W * clearedTangentYSecantZOverlapInvOther W ^ 3

theorem clearedTangentYSecantZOverlapInvTangent_spec :
    clearedTangentYSecantZOverlapPairMap W (tangentDenominator W) * clearedTangentYSecantZOverlapInvTangent W = 1 :=
  (clearedTangentY_secantZ_inverses W (clearedTangentYSecantZOverlapPairMap W)
    (clearedTangentYSecantZOverlapInvY W) (clearedTangentYSecantZOverlapInvOther W)
    (clearedTangentYSecantZOverlapInvY_spec W) (clearedTangentYSecantZOverlapInvOther_spec W)).1

/-- Restriction from the missing denominator chart, using the explicit inverse. -/
def clearedTangentYSecantZOverlapFromTangent : TangentNeighborhoodRing W →+* ClearedTangentYSecantZOverlapRing W :=
  mixedWAwayLift W (clearedTangentYSecantZOverlapPairMap W) (tangentDenominator W)
    (clearedTangentYSecantZOverlapInvTangent W) (clearedTangentYSecantZOverlapInvTangent_spec W)

theorem clearedTangentYSecantZOverlapFromTangent_pair (r : SecantPairRing W) :
    clearedTangentYSecantZOverlapFromTangent W (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYSecantZOverlapRing W) r :=
  mixedWAwayLift_pair W (clearedTangentYSecantZOverlapPairMap W) (tangentDenominator W)
    (clearedTangentYSecantZOverlapInvTangent W) (clearedTangentYSecantZOverlapInvTangent_spec W) r

private theorem clearedTangentYSecantZOverlap_cocone :
    CommRingCat.ofHom (algebraMap (SecantPairRing W) (ClearedTangentYRing W)) ≫
        CommRingCat.ofHom (clearedTangentYSecantZOverlapFromY W) =
      CommRingCat.ofHom (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)) ≫
        CommRingCat.ofHom (clearedTangentYSecantZOverlapFromTangent W) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change clearedTangentYSecantZOverlapFromY W (algebraMap _ _ r) =
    clearedTangentYSecantZOverlapFromTangent W (algebraMap _ _ r)
  rw [clearedTangentYSecantZOverlapFromY_pair, clearedTangentYSecantZOverlapFromTangent_pair]

/-- Factor through the already accepted same-pair Y/Z pushout. -/
def clearedTangentYSecantZOverlapFromTangentYZ : ClearedTangentYZOverlapRing W →+* ClearedTangentYSecantZOverlapRing W :=
  ((clearedTangentYZOverlap_isPushout W).desc
    (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromY W))
    (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromTangent W))
    (clearedTangentYSecantZOverlap_cocone W)).hom

theorem clearedTangentYSecantZOverlapFromTangentYZ_comp_Y :
    (clearedTangentYSecantZOverlapFromTangentYZ W).comp (clearedTangentYZOverlapFromY W) = clearedTangentYSecantZOverlapFromY W := by
  exact congrArg CommRingCat.Hom.hom ((clearedTangentYZOverlap_isPushout W).inl_desc
    (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromY W))
    (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromTangent W))
    (clearedTangentYSecantZOverlap_cocone W))

theorem clearedTangentYSecantZOverlapFromTangentYZ_comp_Tangent :
    (clearedTangentYSecantZOverlapFromTangentYZ W).comp (clearedTangentYZOverlapFromTangent W) = clearedTangentYSecantZOverlapFromTangent W := by
  exact congrArg CommRingCat.Hom.hom ((clearedTangentYZOverlap_isPushout W).inr_desc
    (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromY W))
    (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromTangent W))
    (clearedTangentYSecantZOverlap_cocone W))

theorem clearedTangentYSecantZOverlapFromTangentYZ_pair (r : SecantPairRing W) :
    clearedTangentYSecantZOverlapFromTangentYZ W (algebraMap (SecantPairRing W) (ClearedTangentYZOverlapRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYSecantZOverlapRing W) r := by
  have h := congrArg (fun f : ClearedTangentYRing W →+* ClearedTangentYSecantZOverlapRing W =>
    f (algebraMap (SecantPairRing W) (ClearedTangentYRing W) r))
    (clearedTangentYSecantZOverlapFromTangentYZ_comp_Y W)
  change clearedTangentYSecantZOverlapFromTangentYZ W
    (clearedTangentYZOverlapFromY W (algebraMap _ _ r)) =
    clearedTangentYSecantZOverlapFromY W (algebraMap _ _ r) at h
  simpa only [clearedTangentYZOverlapFromY_pair, clearedTangentYSecantZOverlapFromY_pair] using! h

/-- Factor through the already accepted denominator/denominator overlap. -/
def clearedTangentYSecantZOverlapFromDenominators : TangentSecantOverlapRing W →+* ClearedTangentYSecantZOverlapRing W :=
  mixedWAwayLift W (clearedTangentYSecantZOverlapPairMap W) (secantDifference W * tangentDenominator W)
    (clearedTangentYSecantZOverlapInvOther W * clearedTangentYSecantZOverlapInvTangent W)
    (mixedProduct_inverse (clearedTangentYSecantZOverlapPairMap W) (secantDifference W) (tangentDenominator W)
      (clearedTangentYSecantZOverlapInvOther W) (clearedTangentYSecantZOverlapInvTangent W)
      (clearedTangentYSecantZOverlapInvOther_spec W) (clearedTangentYSecantZOverlapInvTangent_spec W))

theorem clearedTangentYSecantZOverlapFromDenominators_pair (r : SecantPairRing W) :
    clearedTangentYSecantZOverlapFromDenominators W
        (algebraMap (SecantPairRing W) (TangentSecantOverlapRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYSecantZOverlapRing W) r :=
  mixedWAwayLift_pair W _ _ _ _ r

/-- Localization uniqueness identifies the indicated composite. -/
theorem clearedTangentYSecantZOverlapFromDenominators_comp_Secant :
    (clearedTangentYSecantZOverlapFromDenominators W).comp (tangentSecantOverlapFromSecant W) = clearedTangentYSecantZOverlapFromSecant W :=
  mixedLocalization_comp (B := SecantPairRing W) (S := SecantRing W)
    (secantDifference W) (loc := Localization.isLocalization)
    (tangentSecantOverlapFromSecant W) (clearedTangentYSecantZOverlapFromDenominators W) (clearedTangentYSecantZOverlapFromSecant W)
    (tangentSecantOverlapFromSecant_pair W) (clearedTangentYSecantZOverlapFromDenominators_pair W) (clearedTangentYSecantZOverlapFromSecant_pair W)

/-- Localization uniqueness identifies the indicated composite. -/
theorem clearedTangentYSecantZOverlapFromDenominators_comp_Tangent :
    (clearedTangentYSecantZOverlapFromDenominators W).comp (tangentSecantOverlapFromTangent W) = clearedTangentYSecantZOverlapFromTangent W :=
  mixedLocalization_comp (B := SecantPairRing W) (S := TangentNeighborhoodRing W)
    (tangentDenominator W) (loc := Localization.isLocalization)
    (tangentSecantOverlapFromTangent W) (clearedTangentYSecantZOverlapFromDenominators W) (clearedTangentYSecantZOverlapFromTangent W)
    (tangentSecantOverlapFromTangent_pair W) (clearedTangentYSecantZOverlapFromDenominators_pair W) (clearedTangentYSecantZOverlapFromTangent_pair W)

def clearedTangentYSecantZOverlapScheme : Scheme := Spec (CommRingCat.of (ClearedTangentYSecantZOverlapRing W))

def clearedTangentYSecantZOverlapToY : clearedTangentYSecantZOverlapScheme W ⟶ clearedTangentYScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromY W))

def clearedTangentYSecantZOverlapToSecant : clearedTangentYSecantZOverlapScheme W ⟶ secantScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromSecant W))

def clearedTangentYSecantZOverlapToTangent : clearedTangentYSecantZOverlapScheme W ⟶ tangentNeighborhoodScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromTangent W))

def clearedTangentYSecantZOverlapToTangentYZ : clearedTangentYSecantZOverlapScheme W ⟶ clearedTangentYZOverlapScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromTangentYZ W))

def clearedTangentYSecantZOverlapToDenominators : clearedTangentYSecantZOverlapScheme W ⟶ tangentSecantOverlapScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromDenominators W))

theorem clearedTangentYSecantZOverlapToTangentYZ_toY :
    clearedTangentYSecantZOverlapToTangentYZ W ≫ clearedTangentYZOverlapToY W = clearedTangentYSecantZOverlapToY W :=
  mixedSpec_comp (clearedTangentYZOverlapFromY W) (clearedTangentYSecantZOverlapFromTangentYZ W)
    (clearedTangentYSecantZOverlapFromY W) (clearedTangentYSecantZOverlapFromTangentYZ_comp_Y W)

theorem clearedTangentYSecantZOverlapToTangentYZ_toTangent :
    clearedTangentYSecantZOverlapToTangentYZ W ≫ clearedTangentYZOverlapToTangent W = clearedTangentYSecantZOverlapToTangent W :=
  mixedSpec_comp (clearedTangentYZOverlapFromTangent W) (clearedTangentYSecantZOverlapFromTangentYZ W)
    (clearedTangentYSecantZOverlapFromTangent W) (clearedTangentYSecantZOverlapFromTangentYZ_comp_Tangent W)

theorem clearedTangentYSecantZOverlapToDenominators_toSecant :
    clearedTangentYSecantZOverlapToDenominators W ≫ tangentSecantOverlapToSecant W = clearedTangentYSecantZOverlapToSecant W :=
  mixedSpec_comp (tangentSecantOverlapFromSecant W) (clearedTangentYSecantZOverlapFromDenominators W)
    (clearedTangentYSecantZOverlapFromSecant W) (clearedTangentYSecantZOverlapFromDenominators_comp_Secant W)

theorem clearedTangentYSecantZOverlapToDenominators_toTangent :
    clearedTangentYSecantZOverlapToDenominators W ≫ tangentSecantOverlapToTangent W = clearedTangentYSecantZOverlapToTangent W :=
  mixedSpec_comp (tangentSecantOverlapFromTangent W) (clearedTangentYSecantZOverlapFromDenominators W)
    (clearedTangentYSecantZOverlapFromTangent W) (clearedTangentYSecantZOverlapFromDenominators_comp_Tangent W)

/-- Actual mixed-chart compatibility, with no equality or geometric hypothesis. -/
theorem clearedTangentYSecantZOverlap_sum :
    clearedTangentYSecantZOverlapToY W ≫ clearedTangentYSum W =
      clearedTangentYSecantZOverlapToSecant W ≫ secantSum W := by
  calc
    clearedTangentYSecantZOverlapToY W ≫ clearedTangentYSum W =
        clearedTangentYSecantZOverlapToTangentYZ W ≫ (clearedTangentYZOverlapToY W ≫ clearedTangentYSum W) := by
      rw [← Category.assoc, clearedTangentYSecantZOverlapToTangentYZ_toY]
    _ = clearedTangentYSecantZOverlapToTangentYZ W ≫ (clearedTangentYZOverlapToTangent W ≫ tangentNeighborhoodSum W) := by
      rw [clearedTangentYZOverlap_sum]
    _ = clearedTangentYSecantZOverlapToTangent W ≫ tangentNeighborhoodSum W := by
      rw [← Category.assoc, clearedTangentYSecantZOverlapToTangentYZ_toTangent]
    _ = clearedTangentYSecantZOverlapToDenominators W ≫
        (tangentSecantOverlapToTangent W ≫ tangentNeighborhoodSum W) := by
      rw [← Category.assoc, clearedTangentYSecantZOverlapToDenominators_toTangent]
    _ = clearedTangentYSecantZOverlapToDenominators W ≫
        (tangentSecantOverlapToSecant W ≫ secantSum W) := by
      rw [tangentNeighborhoodSum_agrees_secantSum]
    _ = clearedTangentYSecantZOverlapToSecant W ≫ secantSum W := by
      rw [← Category.assoc, clearedTangentYSecantZOverlapToDenominators_toSecant]

end VasiuICM.WeierstrassCubic
