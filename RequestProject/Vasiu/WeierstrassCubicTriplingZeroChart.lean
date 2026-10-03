import RequestProject.Vasiu.WeierstrassCubicTriplingZeroIdeal

/-! # The actual source overlap above the target Y-chart

The overlap D_+(Z*phi(Y)) is identified with the spectrum of the actual affine
cubic ring with Omega inverted. The equivalence is the localization of the
checked Z-chart dehomogenization map, and its normalization and original
base map are retained explicitly.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

local instance : DistribMulAction (AffineCoordinateRing (curve a1 a3))
    (AffineCoordinateRing (curve a1 a3)) :=
  (Semiring.toModule : Module (AffineCoordinateRing (curve a1 a3))
    (AffineCoordinateRing (curve a1 a3))).toDistribMulAction

def zeroImageY : CoordinateRing (curve a1 a3) :=
  triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1)

theorem zeroImageY_mem : zeroImageY a1 a3 ∈ degree (curve a1 a3) 9 :=
  triplingCoordinate_mem_degree a1 a3 1 _ (coord_mem_degree (curve a1 a3) 1)

def zeroSourceDenom : CoordinateRing (curve a1 a3) :=
  z (curve a1 a3) * zeroImageY a1 a3

theorem zeroSourceDenom_mem : zeroSourceDenom a1 a3 ∈ degree (curve a1 a3) 10 :=
  SetLike.mul_mem_graded (z_mem_degree (curve a1 a3)) (zeroImageY_mem a1 a3)

abbrev ZeroSourceRing := Away (degree (curve a1 a3)) (zeroSourceDenom a1 a3)

def zeroSourceTransition : ZChartRing (curve a1 a3) →+* ZeroSourceRing a1 a3 :=
  awayMap (degree (curve a1 a3)) (zeroImageY_mem a1 a3) rfl

/-- The actual fraction phi(Y)/Z^9 inverted in the source Z-chart. -/
def zeroSourceLocalizingElem : ZChartRing (curve a1 a3) :=
  Away.isLocalizationElem (z_mem_degree (curve a1 a3)) (zeroImageY_mem a1 a3)

local instance zeroSourceAlgebra :
    Algebra (ZChartRing (curve a1 a3)) (ZeroSourceRing a1 a3) :=
  (zeroSourceTransition a1 a3).toAlgebra

local instance zeroSourceIsLocalization :
    IsLocalization.Away (zeroSourceLocalizingElem a1 a3) (ZeroSourceRing a1 a3) :=
  Away.isLocalization_mul (z_mem_degree (curve a1 a3))
    (zeroImageY_mem a1 a3) (rfl : zeroSourceDenom a1 a3 =
      z (curve a1 a3) * zeroImageY a1 a3) (by decide)

/-- The localization element is the actual Omega polynomial under dehomogenization. -/
theorem chartToAffine_zeroSourceLocalizingElem :
    chartToAffine (curve a1 a3) (zeroSourceLocalizingElem a1 a3) =
      affineTriplingOmega a1 a3 := by
  unfold zeroSourceLocalizingElem Away.isLocalizationElem
  rw [chartToAffine_mk, pow_one]
  exact dehom_triplingCoordinate_y a1 a3

private theorem zeroSource_powers_map :
    (Submonoid.powers (zeroSourceLocalizingElem a1 a3)).map
        ((zChartRingEquiv (curve a1 a3)).toMonoidHom :
          ZChartRing (curve a1 a3) →* AffineCoordinateRing (curve a1 a3)) =
      Submonoid.powers (affineTriplingOmega a1 a3) := by
  calc
    _ = Submonoid.powers ((zChartRingEquiv (curve a1 a3))
        (zeroSourceLocalizingElem a1 a3)) := Submonoid.map_powers _ _
    _ = _ := congrArg Submonoid.powers (chartToAffine_zeroSourceLocalizingElem a1 a3)

private def zeroSourceBaseHom : ZChartRing (curve a1 a3) →+*
    AffineCoordinateRing (curve a1 a3) := chartToAffine (curve a1 a3)

private theorem zeroSource_powers_map_ring :
    (Submonoid.powers (zeroSourceLocalizingElem a1 a3)).map (zeroSourceBaseHom a1 a3) =
      Submonoid.powers (affineTriplingOmega a1 a3) := by
  calc
    _ = Submonoid.powers (zeroSourceBaseHom a1 a3 (zeroSourceLocalizingElem a1 a3)) :=
      Submonoid.map_powers _ _
    _ = _ := congrArg Submonoid.powers (chartToAffine_zeroSourceLocalizingElem a1 a3)

/-- Localization of the explicit chart equivalence, with its actual coefficient map. -/
def zeroSourceRingEquiv : ZeroSourceRing a1 a3 ≃+* TriplingZeroAffineDomain a1 a3 :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (zeroSourceLocalizingElem a1 a3))
    (T := Submonoid.powers (affineTriplingOmega a1 a3))
    (ZeroSourceRing a1 a3) (TriplingZeroAffineDomain a1 a3)
    (zChartRingEquiv (curve a1 a3)) (zeroSource_powers_map a1 a3)

/-- The ring equivalence agrees with the actual Z-chart transition on every element. -/
theorem zeroSourceRingEquiv_transition (b : ZChartRing (curve a1 a3)) :
    zeroSourceRingEquiv a1 a3 (zeroSourceTransition a1 a3 b) =
      zeroAffineMap a1 a3 (chartToAffine (curve a1 a3) b) := by
  change IsLocalization.map (TriplingZeroAffineDomain a1 a3)
      (zeroSourceBaseHom a1 a3)
      ((Submonoid.powers (zeroSourceLocalizingElem a1 a3)).le_comap_of_map_le
        (le_of_eq (zeroSource_powers_map_ring a1 a3)))
      (algebraMap (ZChartRing (curve a1 a3)) (ZeroSourceRing a1 a3) b) =
    algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingZeroAffineDomain a1 a3)
      ((zChartRingEquiv (curve a1 a3)) b)
  exact IsLocalization.map_eq _ b

/-- Maps out of this localization are determined by the genuine Z-chart transition. -/
theorem zeroSourceRingHom_ext {S : Type*} [CommRing S]
    {f g : ZeroSourceRing a1 a3 →+* S}
    (h : ∀ b, f (zeroSourceTransition a1 a3 b) = g (zeroSourceTransition a1 a3 b)) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (zeroSourceLocalizingElem a1 a3))
    (RingHom.ext h)

/-- The exact source overlap, as an open subscheme of the original cubic. -/
def zeroSourceOpen : (projectiveScheme (curve a1 a3)).Opens :=
  Proj.basicOpen (degree (curve a1 a3)) (zeroSourceDenom a1 a3)

/-- D_+(Z*phi(Y)) is the spectrum of B[1/Omega] by the actual normalization maps. -/
def zeroSourceChartIso : (zeroSourceOpen a1 a3).toScheme ≅
    Spec (CommRingCat.of (TriplingZeroAffineDomain a1 a3)) :=
  Proj.basicOpenIsoSpec (degree (curve a1 a3)) (zeroSourceDenom a1 a3)
      (zeroSourceDenom_mem a1 a3) (by decide) ≪≫
    (Scheme.Spec.mapIso (zeroSourceRingEquiv a1 a3).toCommRingCatIso.op).symm

def zeroSourceι : Spec (CommRingCat.of (TriplingZeroAffineDomain a1 a3)) ⟶
    projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom (zeroSourceRingEquiv a1 a3).toRingHom) ≫
    Proj.awayι (degree (curve a1 a3)) (zeroSourceDenom a1 a3)
      (zeroSourceDenom_mem a1 a3) (by decide)

@[reassoc] theorem zeroSourceChartIso_inv_ι :
    (zeroSourceChartIso a1 a3).inv ≫ (zeroSourceOpen a1 a3).ι =
      zeroSourceι a1 a3 := by
  simp only [zeroSourceChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- The source identification retains the actual affine Z-chart inclusion. -/
theorem zeroSourceι_eq_affine :
    zeroSourceι a1 a3 =
      Spec.map (CommRingCat.ofHom ((zeroAffineMap a1 a3).comp
        (chartToAffine (curve a1 a3)))) ≫ zChartInclusion (curve a1 a3) := by
  have hcomp : (zeroSourceRingEquiv a1 a3).toRingHom.comp
      (zeroSourceTransition a1 a3) =
        (zeroAffineMap a1 a3).comp (chartToAffine (curve a1 a3)) :=
    RingHom.ext (zeroSourceRingEquiv_transition a1 a3)
  rw [← hcomp, zeroSourceι]
  change _ = Spec.map (CommRingCat.ofHom (zeroSourceTransition a1 a3) ≫
    CommRingCat.ofHom (zeroSourceRingEquiv a1 a3).toRingHom) ≫ _
  rw [Spec.map_comp]
  change _ = (Spec.map (CommRingCat.ofHom (zeroSourceRingEquiv a1 a3).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (zeroSourceTransition a1 a3))) ≫
      Proj.awayι (degree (curve a1 a3)) (z (curve a1 a3))
        (z_mem_degree (curve a1 a3)) (by decide)
  rw [Category.assoc]
  unfold zeroSourceTransition
  rw [Proj.SpecMap_awayMap_awayι]

/-- The source open is over the original coefficient ring through the actual maps. -/
@[reassoc] theorem zeroSourceι_over :
    zeroSourceι a1 a3 ≫ structureMorphism (curve a1 a3) =
      Spec.map (CommRingCat.ofHom ((zeroAffineMap a1 a3).comp
        (algebraMap A (AffineCoordinateRing (curve a1 a3))))) := by
  rw [zeroSourceι_eq_affine, Category.assoc, zChartInclusion_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change zeroAffineMap a1 a3
    (chartToAffine (curve a1 a3) (zChartBaseMap (curve a1 a3) a)) =
      zeroAffineMap a1 a3 (algebraMap A (AffineCoordinateRing (curve a1 a3)) a)
  rw [chartToAffine_base]

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroSourceChartIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroSourceι_eq_affine
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroSourceι_over
