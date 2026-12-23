import RequestProject.Vasiu.WeierstrassCubicTriplingZeroChart
import RequestProject.Vasiu.WeierstrassCubicTriplingInfinity

/-! # The actual source Y overlap for the infinity zero-fibre algebra

D_+(Y*phi(Y)) is identified with the existing source Y-chart localized at
its actual homogeneous image H. The map retains dehomogenization, source
inclusion and the original coefficient ring. No fibre isomorphism is assumed.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


local instance : DistribMulAction (TriplingYRing a1 a3)
    (TriplingYRing a1 a3) :=
  (Semiring.toModule : Module (TriplingYRing a1 a3)
    (TriplingYRing a1 a3)).toDistribMulAction

private theorem dehomYCubic_algebraMap (a : A) :
    dehomYCubic (curve a1 a3) (algebraMap A (CoordinateRing (curve a1 a3)) a) =
      (algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a := by
  rw [← quotientMap_C a1 a3 a, dehomYCubic_quotientMap]
  simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (yIdeal (curve a1 a3))).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

private theorem dehomYCubic_coord (i : Fin 3) :
    dehomYCubic (curve a1 a3) (coord (curve a1 a3) i) =
      (![affineU (curve a1 a3), 1, affineV (curve a1 a3)] : Fin 3 → TriplingYRing a1 a3) i := by
  fin_cases i <;> simp [coord, yDehomogenize, affineU, affineV]

/-- The existing source Y-coordinate H is the image of the actual homogeneous phi(Y). -/
theorem dehomYCubic_zeroImageY :
    dehomYCubic (curve a1 a3) (zeroImageY a1 a3) = triplingYH a1 a3 := by
  rw [zeroImageY, triplingCoordinateHom_coord]
  change dehomYCubic (curve a1 a3) (quotientMap (curve a1 a3) (HY a1 a3)) = _
  rw [quotientMap_HY, map_hy]
  simp only [dehomYCubic_algebraMap, dehomYCubic_coord]
  rfl

/-- The actual homogeneous source Y-chart inclusion. -/
def sourceYChartι : Spec (CommRingCat.of (YChartRing (curve a1 a3))) ⟶
    projectiveScheme (curve a1 a3) :=
  Proj.awayι (degree (curve a1 a3)) (y (curve a1 a3))
    (y_mem_degree (curve a1 a3)) (by decide)

@[reassoc] theorem sourceYChartι_over :
    sourceYChartι a1 a3 ≫ structureMorphism (curve a1 a3) =
      Spec.map (CommRingCat.ofHom (yChartBaseMap (curve a1 a3))) := by
  rw [sourceYChartι, structureMorphism, ← Category.assoc, Proj.awayι_toSpecZero,
    ← Spec.map_comp]
  rfl

def infinityChartDenom : CoordinateRing (curve a1 a3) :=
  y (curve a1 a3) * zeroImageY a1 a3

theorem infinityChartDenom_mem : infinityChartDenom a1 a3 ∈ degree (curve a1 a3) 10 :=
  SetLike.mul_mem_graded (y_mem_degree (curve a1 a3)) (zeroImageY_mem a1 a3)

abbrev InfinityChartRing := Away (degree (curve a1 a3)) (infinityChartDenom a1 a3)

def infinityChartTransition : YChartRing (curve a1 a3) →+* InfinityChartRing a1 a3 :=
  awayMap (degree (curve a1 a3)) (zeroImageY_mem a1 a3) rfl

/-- The actual fraction phi(Y)/Y^9 inverted in the source Y-chart. -/
def infinityChartLocalizingElem : YChartRing (curve a1 a3) :=
  Away.isLocalizationElem (y_mem_degree (curve a1 a3)) (zeroImageY_mem a1 a3)

local instance infinityChartAlgebra :
    Algebra (YChartRing (curve a1 a3)) (InfinityChartRing a1 a3) :=
  (infinityChartTransition a1 a3).toAlgebra

local instance infinityChartIsLocalization :
    IsLocalization.Away (infinityChartLocalizingElem a1 a3) (InfinityChartRing a1 a3) :=
  Away.isLocalization_mul (y_mem_degree (curve a1 a3))
    (zeroImageY_mem a1 a3) (rfl : infinityChartDenom a1 a3 =
      y (curve a1 a3) * zeroImageY a1 a3) (by decide)

/-- The localization element is the actual H polynomial under dehomogenization. -/
theorem yChartToAffine_infinityChartLocalizingElem :
    yChartToAffine (curve a1 a3) (infinityChartLocalizingElem a1 a3) =
      triplingYH a1 a3 := by
  unfold infinityChartLocalizingElem Away.isLocalizationElem
  rw [yChartToAffine_mk, pow_one]
  exact dehomYCubic_zeroImageY a1 a3

private theorem infinityChart_powers_map :
    (Submonoid.powers (infinityChartLocalizingElem a1 a3)).map
        ((yChartRingEquiv (curve a1 a3)).toMonoidHom :
          YChartRing (curve a1 a3) →* TriplingYRing a1 a3) =
      Submonoid.powers (triplingYH a1 a3) := by
  calc
    _ = Submonoid.powers ((yChartRingEquiv (curve a1 a3))
        (infinityChartLocalizingElem a1 a3)) := Submonoid.map_powers _ _
    _ = _ := congrArg Submonoid.powers (yChartToAffine_infinityChartLocalizingElem a1 a3)

private def infinityChartBaseHom : YChartRing (curve a1 a3) →+*
    TriplingYRing a1 a3 := yChartToAffine (curve a1 a3)

private theorem infinityChart_powers_map_ring :
    (Submonoid.powers (infinityChartLocalizingElem a1 a3)).map (infinityChartBaseHom a1 a3) =
      Submonoid.powers (triplingYH a1 a3) := by
  calc
    _ = Submonoid.powers (infinityChartBaseHom a1 a3 (infinityChartLocalizingElem a1 a3)) :=
      Submonoid.map_powers _ _
    _ = _ := congrArg Submonoid.powers (yChartToAffine_infinityChartLocalizingElem a1 a3)

/-- Localization of the explicit chart equivalence, with its actual coefficient map. -/
def infinityChartRingEquiv : InfinityChartRing a1 a3 ≃+* TriplingZeroYDomain a1 a3 :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (infinityChartLocalizingElem a1 a3))
    (T := Submonoid.powers (triplingYH a1 a3))
    (InfinityChartRing a1 a3) (TriplingZeroYDomain a1 a3)
    (yChartRingEquiv (curve a1 a3)) (infinityChart_powers_map a1 a3)

/-- The ring equivalence agrees with the actual Y-chart transition on every element. -/
theorem infinityChartRingEquiv_transition (b : YChartRing (curve a1 a3)) :
    infinityChartRingEquiv a1 a3 (infinityChartTransition a1 a3 b) =
      zeroYMap a1 a3 (yChartToAffine (curve a1 a3) b) := by
  change IsLocalization.map (TriplingZeroYDomain a1 a3)
      (infinityChartBaseHom a1 a3)
      ((Submonoid.powers (infinityChartLocalizingElem a1 a3)).le_comap_of_map_le
        (le_of_eq (infinityChart_powers_map_ring a1 a3)))
      (algebraMap (YChartRing (curve a1 a3)) (InfinityChartRing a1 a3) b) =
    algebraMap (TriplingYRing a1 a3) (TriplingZeroYDomain a1 a3)
      ((yChartRingEquiv (curve a1 a3)) b)
  exact IsLocalization.map_eq _ b

/-- Maps out of this localization are determined by the genuine Z-chart transition. -/
theorem infinityChartRingHom_ext {S : Type*} [CommRing S]
    {f g : InfinityChartRing a1 a3 →+* S}
    (h : ∀ b, f (infinityChartTransition a1 a3 b) = g (infinityChartTransition a1 a3 b)) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (infinityChartLocalizingElem a1 a3))
    (RingHom.ext h)

/-- The exact source overlap, as an open subscheme of the original cubic. -/
def infinityChartOpen : (projectiveScheme (curve a1 a3)).Opens :=
  Proj.basicOpen (degree (curve a1 a3)) (infinityChartDenom a1 a3)

/-- D_+(Y*phi(Y)) is the spectrum of YAffineRing[1/H] by the actual normalization maps. -/
def infinitySourceChartIso : (infinityChartOpen a1 a3).toScheme ≅
    Spec (CommRingCat.of (TriplingZeroYDomain a1 a3)) :=
  Proj.basicOpenIsoSpec (degree (curve a1 a3)) (infinityChartDenom a1 a3)
      (infinityChartDenom_mem a1 a3) (by decide) ≪≫
    (Scheme.Spec.mapIso (infinityChartRingEquiv a1 a3).toCommRingCatIso.op).symm

def infinityChartι : Spec (CommRingCat.of (TriplingZeroYDomain a1 a3)) ⟶
    projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom (infinityChartRingEquiv a1 a3).toRingHom) ≫
    Proj.awayι (degree (curve a1 a3)) (infinityChartDenom a1 a3)
      (infinityChartDenom_mem a1 a3) (by decide)

@[reassoc] theorem infinitySourceChartIso_inv_ι :
    (infinitySourceChartIso a1 a3).inv ≫ (infinityChartOpen a1 a3).ι =
      infinityChartι a1 a3 := by
  simp only [infinitySourceChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- The source identification retains the actual affine Z-chart inclusion. -/
theorem infinityChartι_eq_affine :
    infinityChartι a1 a3 =
      Spec.map (CommRingCat.ofHom ((zeroYMap a1 a3).comp
        (yChartToAffine (curve a1 a3)))) ≫ sourceYChartι a1 a3 := by
  have hcomp : (infinityChartRingEquiv a1 a3).toRingHom.comp
      (infinityChartTransition a1 a3) =
        (zeroYMap a1 a3).comp (yChartToAffine (curve a1 a3)) :=
    RingHom.ext (infinityChartRingEquiv_transition a1 a3)
  rw [← hcomp, infinityChartι]
  change _ = Spec.map (CommRingCat.ofHom (infinityChartTransition a1 a3) ≫
    CommRingCat.ofHom (infinityChartRingEquiv a1 a3).toRingHom) ≫ _
  rw [Spec.map_comp]
  change _ = (Spec.map (CommRingCat.ofHom (infinityChartRingEquiv a1 a3).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (infinityChartTransition a1 a3))) ≫
      Proj.awayι (degree (curve a1 a3)) (y (curve a1 a3))
        (y_mem_degree (curve a1 a3)) (by decide)
  rw [Category.assoc]
  unfold infinityChartTransition
  rw [Proj.SpecMap_awayMap_awayι]

/-- The source open is over the original coefficient ring through the actual maps. -/
@[reassoc] theorem infinityChartι_over :
    infinityChartι a1 a3 ≫ structureMorphism (curve a1 a3) =
      Spec.map (CommRingCat.ofHom ((zeroYMap a1 a3).comp
        (algebraMap A (TriplingYRing a1 a3)))) := by
  rw [infinityChartι_eq_affine, Category.assoc, sourceYChartι_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change zeroYMap a1 a3
    (yChartToAffine (curve a1 a3) (yChartBaseMap (curve a1 a3) a)) =
      zeroYMap a1 a3 ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a)
  rw [yChartToAffine_base]

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.infinitySourceChartIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.infinityChartι_eq_affine
#print axioms VasiuICM.WeierstrassCubic.Tripling.infinityChartι_over
