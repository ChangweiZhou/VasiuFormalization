import RequestProject.Vasiu.StandardModularFineLevelThreeTorsion
import RequestProject.Vasiu.EllipticCurveThreeTorsionBound

/-!
# The fibrewise three-torsion is exactly spanned by the two universal sections

`RequestProject/Vasiu/StandardModularFineLevelThreeTorsion.lean` proves that in
every field-valued fibre of the explicit fine level-three family the two
universal sections have exact order three and are *independent*: the
coefficient map

`(ℤ/3) × (ℤ/3) → E(K)`,  `(m, n) ↦ m · P₁ + n · P₂`

is **injective**.  That is strictly weaker than a level-three structure: it
does not rule out further three-torsion outside the span.

This module closes that gap.  Combining the independence statement with the
genuine cardinality theorem
`EllipticCurveThreeTorsion.threeTorsion_ncard_le_nine` — proved from the
three-division polynomial, not assumed — the coefficient map is **surjective
onto the actual fibrewise three-torsion subgroup**, and therefore an
isomorphism

`fibreThreeTorsionEquiv : (ZMod 3 × ZMod 3) ≃+ fibreThreeTorsion phi`.

Main declarations:

* `fibreThreeTorsion`: the subgroup of points killed by three in the fibre;
* `fibreCoefficientMap`: the coefficient homomorphism of the two sections;
* `fibreCoefficientMap_injective`: injectivity, from independence;
* `fibreCoefficientMap_range_eq`: the range is exactly the three-torsion;
* `fibreCoefficientMap_surjective_onto_threeTorsion` and
  `exists_zsmul_add_zsmul_eq_of_three_nsmul_eq_zero`: the surjectivity
  statement, in `ZMod 3` and in `ℤ` coefficients;
* `fibreThreeTorsionEquiv`, `fibreThreeTorsion_card_eq_nine`.

This is a statement about the field-valued fibres of the fixed scheme.  It is
**not** a scheme-valued (functor-of-points) fine-moduli representability
statement, and none is claimed here.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] (phi : CoordinateRing →+* K)

/-! ## The fibrewise three-torsion subgroup -/

/-- The three-torsion subgroup of the fibre of the universal level-three
family over a field-valued point of the coordinate ring. -/
def fibreThreeTorsion : AddSubgroup (fibreCurve phi).toAffine.Point where
  carrier := {P | (3 : ℕ) • P = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [smul_neg, ha, neg_zero]

@[simp] theorem mem_fibreThreeTorsion {P : (fibreCurve phi).toAffine.Point} :
    P ∈ fibreThreeTorsion phi ↔ (3 : ℕ) • P = 0 := Iff.rfl

theorem fibreThreeTorsion_coe :
    (fibreThreeTorsion phi : Set (fibreCurve phi).toAffine.Point)
      = {P | (3 : ℕ) • P = 0} := rfl

omit [DecidableEq K] in
/-- `3` is invertible in the base field of a fibre: the fine-level coordinate
ring is a `ℚ`-algebra, so `3` is already a unit there. -/
theorem fibre_three_ne_zero (f : CoordinateRing →+* K) : (3 : K) ≠ 0 := by
  have hu : IsUnit (3 : CoordinateRing) := by
    have h3 : (3 : CoordinateRing) = algebraMap ℚ CoordinateRing 3 :=
      (map_ofNat (algebraMap ℚ CoordinateRing) 3).symm
    rw [h3]
    exact ((by norm_num : (3 : ℚ) ≠ 0).isUnit).map _
  have hne := (hu.map f).ne_zero
  rwa [map_ofNat] at hne

theorem fibreThreeTorsion_finite :
    ((fibreThreeTorsion phi : Set (fibreCurve phi).toAffine.Point)).Finite := by
  rw [fibreThreeTorsion_coe]
  exact EllipticCurveThreeTorsion.threeTorsion_finite _ (fibre_three_ne_zero phi)

theorem fibreThreeTorsion_ncard_le_nine :
    ((fibreThreeTorsion phi : Set (fibreCurve phi).toAffine.Point)).ncard ≤ 9 := by
  rw [fibreThreeTorsion_coe]
  exact EllipticCurveThreeTorsion.threeTorsion_ncard_le_nine _
    (fibre_three_ne_zero phi)

/-! ## The coefficient map of the two universal sections -/

theorem firstFibreSection_three_zsmul :
    (3 : ℤ) • firstFibreSection phi = 0 := by
  refine addOrderOf_dvd_iff_zsmul_eq_zero.mp ?_
  rw [firstFibreSection_addOrderOf]
  norm_num

theorem secondFibreSection_three_zsmul :
    (3 : ℤ) • secondFibreSection phi = 0 := by
  refine addOrderOf_dvd_iff_zsmul_eq_zero.mp ?_
  rw [secondFibreSection_addOrderOf]
  norm_num

/-- The `ℤ/3`-indexed multiples of a point killed by three. -/
def zmodMultiples {G : Type*} [AddCommGroup G] (P : G) (h : (3 : ℤ) • P = 0) :
    ZMod 3 →+ G :=
  ZMod.lift 3 ⟨zmultiplesHom G P, by simpa using! h⟩

@[simp] theorem zmodMultiples_intCast {G : Type*} [AddCommGroup G] (P : G)
    (h : (3 : ℤ) • P = 0) (k : ℤ) :
    zmodMultiples P h ((k : ZMod 3)) = k • P := by
  simp only [zmodMultiples, ZMod.lift_coe, zmultiplesHom_apply]

/-- **The coefficient map of the two universal level-three sections** in the
fibre over `phi`. -/
def fibreCoefficientMap :
    (ZMod 3 × ZMod 3) →+ (fibreCurve phi).toAffine.Point :=
  AddMonoidHom.coprod
    (zmodMultiples (firstFibreSection phi) (firstFibreSection_three_zsmul phi))
    (zmodMultiples (secondFibreSection phi) (secondFibreSection_three_zsmul phi))

@[simp] theorem fibreCoefficientMap_intCast (m n : ℤ) :
    fibreCoefficientMap phi ((m : ZMod 3), (n : ZMod 3))
      = m • firstFibreSection phi + n • secondFibreSection phi := by
  simp [fibreCoefficientMap]

/-- The coefficient map lands in the three-torsion subgroup. -/
theorem fibreCoefficientMap_mem (p : ZMod 3 × ZMod 3) :
    fibreCoefficientMap phi p ∈ fibreThreeTorsion phi := by
  have hz : ∀ a : ZMod 3, (3 : ℕ) • a = 0 := by
    intro a
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h3 : (3 : ℕ) • p = 0 :=
    Prod.ext (by simpa using! hz p.1) (by simpa using! hz p.2)
  rw [mem_fibreThreeTorsion, ← map_nsmul, h3, map_zero]

/-- **Injectivity of the coefficient map**, i.e. the independence of the two
universal sections, restated on `ZMod 3` coefficients. -/
theorem fibreCoefficientMap_injective :
    Function.Injective (fibreCoefficientMap phi) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ h
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective b
  rw [fibreCoefficientMap_intCast] at h
  obtain ⟨hm, hn⟩ := fibreSections_independent phi m n h
  refine Prod.ext ?_ ?_ <;> simp only
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mpr (by exact_mod_cast hm)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mpr (by exact_mod_cast hn)

theorem fibreCoefficientMap_range_ncard :
    (Set.range (fibreCoefficientMap phi)).ncard = 9 := by
  rw [← Set.image_univ, (fibreCoefficientMap_injective phi).injOn.ncard_image,
    Set.ncard_univ]
  simp [Nat.card_eq_fintype_card]

/-! ## Surjectivity onto the fibrewise three-torsion -/

/-- **The range of the coefficient map is exactly the fibrewise three-torsion
subgroup.**  The inclusion `⊆` is formal; the reverse inclusion is the content,
and comes from the cardinality bound
`EllipticCurveThreeTorsion.threeTorsion_ncard_le_nine`. -/
theorem fibreCoefficientMap_range_eq :
    Set.range (fibreCoefficientMap phi)
      = (fibreThreeTorsion phi : Set (fibreCurve phi).toAffine.Point) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (fibreThreeTorsion_finite phi)
  · rintro _ ⟨p, rfl⟩
    exact fibreCoefficientMap_mem phi p
  · rw [fibreCoefficientMap_range_ncard]
    exact fibreThreeTorsion_ncard_le_nine phi

/-- **Fibrewise surjectivity.**  Every point of the fibre killed by three is a
`ℤ/3`-combination of the two universal sections. -/
theorem fibreCoefficientMap_surjective_onto_threeTorsion
    {P : (fibreCurve phi).toAffine.Point} (hP : (3 : ℕ) • P = 0) :
    ∃ p : ZMod 3 × ZMod 3, fibreCoefficientMap phi p = P := by
  have : P ∈ Set.range (fibreCoefficientMap phi) := by
    rw [fibreCoefficientMap_range_eq]; exact hP
  exact this

/-- The same statement with integer coefficients. -/
theorem exists_zsmul_add_zsmul_eq_of_three_nsmul_eq_zero
    {P : (fibreCurve phi).toAffine.Point} (hP : (3 : ℕ) • P = 0) :
    ∃ m n : ℤ,
      m • firstFibreSection phi + n • secondFibreSection phi = P := by
  obtain ⟨⟨a, b⟩, hab⟩ := fibreCoefficientMap_surjective_onto_threeTorsion phi hP
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective b
  exact ⟨m, n, by rwa [fibreCoefficientMap_intCast] at hab⟩

/-! ## The fibrewise level-three isomorphism -/

/-- The coefficient map, corestricted to the three-torsion subgroup. -/
def fibreCoefficientHom : (ZMod 3 × ZMod 3) →+ fibreThreeTorsion phi :=
  (fibreCoefficientMap phi).codRestrict _ (fibreCoefficientMap_mem phi)

theorem fibreCoefficientHom_bijective :
    Function.Bijective (fibreCoefficientHom phi) := by
  constructor
  · intro p q h
    exact fibreCoefficientMap_injective phi (congrArg Subtype.val h)
  · rintro ⟨P, hP⟩
    obtain ⟨p, hp⟩ :=
      fibreCoefficientMap_surjective_onto_threeTorsion phi
        ((mem_fibreThreeTorsion phi).mp hP)
    exact ⟨p, Subtype.ext hp⟩

/-- **The fibrewise level-three structure theorem.**  In every field-valued
fibre of the fixed fine level-three family, the two universal sections give an
isomorphism `(ℤ/3)² ≃ E[3]` onto the *actual* three-torsion subgroup. -/
def fibreThreeTorsionEquiv : (ZMod 3 × ZMod 3) ≃+ fibreThreeTorsion phi :=
  AddEquiv.ofBijective _ (fibreCoefficientHom_bijective phi)

@[simp] theorem fibreThreeTorsionEquiv_apply (p : ZMod 3 × ZMod 3) :
    (fibreThreeTorsionEquiv phi p : (fibreCurve phi).toAffine.Point)
      = fibreCoefficientMap phi p := rfl

/-- The fibrewise three-torsion subgroup has exactly nine points. -/
theorem fibreThreeTorsion_ncard_eq_nine :
    ((fibreThreeTorsion phi : Set (fibreCurve phi).toAffine.Point)).ncard = 9 := by
  rw [← fibreCoefficientMap_range_eq, fibreCoefficientMap_range_ncard]

/-! ## Non-vacuity: admissible parameter pairs -/

section Parameters

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] (beta gamma : K)

/-- Every admissible parameter pair over a field of characteristic zero gives
an elliptic curve whose **entire** three-torsion group is spanned by the two
universal sections, not merely a `(ℤ/3)²` inside it. -/
def paramThreeTorsionEquiv (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0) (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0) :
    (ZMod 3 × ZMod 3)
      ≃+ fibreThreeTorsion (paramHom beta gamma hrel hgamma ha3 hsf) :=
  fibreThreeTorsionEquiv _

end Parameters

end

end StandardModularFineLevelThreeScheme
end VasiuICM
