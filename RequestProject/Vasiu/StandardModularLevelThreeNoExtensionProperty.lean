import RequestProject.Vasiu.StandardModularLevelThreeModelNormalization
import RequestProject.Vasiu.StandardModularLevelThreeEvaluation

/-!
# The fine level-three model does not have the extension property

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 3): the extension property (EP) of a scheme `T`
  over `O`: for every healthy regular scheme `Y` over `O`, every `L`-morphism
  `Y_L → T_L` extends uniquely to an `O`-morphism `Y → T`.
* `Va3_src/Va3_2003.tex`, 3.2.3 2), 6): an *integral canonical model* is a
  **smooth integral model** — i.e. a pro-étale cover of a finite-level quotient,
  the projective limit over the prime-to-`p` levels — having the EP.
* `Va3_src/Va3_2003.tex`, 3.2.3.1 2): "any DVR of mixed characteristic is a
  healthy regular scheme", so the EP is tested against one-dimensional bases as
  well.

This module settles, as mathematics, the one premise that the fixed modular
production still carried as an external input, namely
`StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty`:
**it is false.**

The reason is the classical one.  A `K`-point of the fine level-three modular
curve is an elliptic curve with full level-three structure over `K`; full
level-`3` structure forces at worst semistable reduction (Raynaud), *not* good
reduction, so such a point need not extend over the arithmetic base.  Points of
multiplicative reduction are exactly the points that specialise into the cusps.
Concretely, over `K = Frac(O_(v))` adjoined `ζ₃` the level-three coordinates

`B = 1/p`,  `C = (ζ² - 1)/p`

satisfy the level-three relation `B³ = (B+C)³` and make the inverted
denominator `C·a₃·(a₁³-27a₃)` invertible, so they define a genuine point of the
level-three curve; but `1/p` is not integral, so the point does not extend.

Because the test class of `ICMGeometry.HealthyRegularTestClass` always contains
every smooth `O`-scheme (Faltings' theorem, `healthy_of_smooth`), and because
the level-three model is itself smooth over `O`, the counterexample can even be
run with the model as its own test scheme: the resulting `K`-endomorphism of the
generic fibre sends the coordinate `B` to the constant `1/p`.

Consequences, recorded in `not_isIntegralCanonicalModel_levelThreeModel`:

* the finite-level model is **not** an integral canonical model, for **any**
  test class;
* hence `Va3LevelThreeExtensionProperty p hp T` is false for every `T`.

This is not a defect of the construction of the model: it is the statement that
Vasiu's EP is a property of the *pro-étale limit over all prime-to-`p` levels*,
not of a single finite level.  What is missing to run the source argument is
therefore the infinite-level tower and the Néron–Ogg–Shafarevich criterion for
it, not a repair of the level-three model.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularLevelThreeNoExtensionProperty

open CategoryTheory AlgebraicGeometry Limits
open StandardModularIntegralLevelThree StandardModularIntegralLevelThreeModel
open StandardModularIntegralComponentBase
open StandardModularLevelThreeEvaluation

attribute [local instance 0] instAlgebraAtPrimeFractionRing

-- Dec 2 Mathlib: with all of Mathlib imported, these searches did not finish (the self action of
-- `AffineRing R` behind every module structure on `CoordinateRing R`, and the `SMul` that `≃ₐ`
-- now takes on its own); these are the intended instances, given once.
local instance affineRing_distribMulActionSelf' (R : Type) [CommRing R] :
    DistribMulAction (AffineRing R) (AffineRing R) :=
  (Semiring.toModule : Module (AffineRing R) (AffineRing R)).toDistribMulAction
local instance (priority := high) coordinateRing_smulFrac (O : Type) [CommRing O] :
    SMul (CoordinateRing O) (CoordinateRing (FractionRing O)) := Algebra.toSMul

/-! ## 1. The non-integral level-three point over a quadratic cyclotomic field -/

section Point

variable (F : Type) [Field F] [Fact (Irreducible (polynomial F))]

/-- The cube root of unity of `F[X]/(X²+X+1)`. -/
theorem root_sq_sub_one_coords :
    AdjoinRoot.root (polynomial F) ^ 2 - 1
      = algebraMap F (Extension F) (-2)
        + algebraMap F (Extension F) (-1) * AdjoinRoot.root (polynomial F) := by
  have hrel := root_relation F
  simp only [map_neg, map_ofNat, map_one]
  linear_combination hrel

/-- **The non-integral point of the fine level-three curve.**

For a nonzero `P` of `F` (in the application `P = p`, the residue
characteristic) the level-three coordinates

`B = 1/P`,  `C = (ζ² - 1)/P`

satisfy the level-three relation and invert the level-three denominator, so
they define a point of the fine level-three curve with values in the quadratic
cyclotomic extension `F[ζ]`.  In the arithmetic application `1/P` is not
integral, which is what makes this point a counterexample to the extension
property. -/
theorem exists_levelThreePoint_inverse (P : F) (hP : P ≠ 0) (h6 : (6 : F) ≠ 0)
    (hbeta : -9 * P ^ 2 + 81 * P - 162 ≠ 0) :
    ∃ bb cc : Extension F, algebraMap F (Extension F) P * bb = 1 ∧
      bb ^ 3 = (bb + cc) ^ 3 ∧
      IsUnit (cc * (-3 * cc ^ 2 - bb - 3 * bb * cc) *
        ((3 * cc - 1) ^ 3 - 27 * (-3 * cc ^ 2 - bb - 3 * bb * cc))) := by
  set s : Extension F := algebraMap F (Extension F) P with hs
  have hs0 : s ≠ 0 := by
    rw [hs, Ne, map_eq_zero_iff _ (algebraMap F (Extension F)).injective]
    exact hP
  set ze : Extension F := AdjoinRoot.root (polynomial F) with hze
  have hrel : ze ^ 2 + ze + 1 = 0 := root_relation F
  have hze2 : ze ^ 2 = -ze - 1 := by linear_combination hrel
  have hze3 : ze ^ 3 = 1 := by linear_combination (ze - 1) * hrel
  refine ⟨s⁻¹, (ze ^ 2 - 1) * s⁻¹, mul_inv_cancel₀ hs0, ?_, ?_⟩
  · have hsum : s⁻¹ + (ze ^ 2 - 1) * s⁻¹ = ze ^ 2 * s⁻¹ := by ring
    rw [hsum]
    calc (s⁻¹) ^ 3 = ((ze ^ 3) ^ 2) * (s⁻¹) ^ 3 := by rw [hze3]; ring
      _ = (ze ^ 2 * s⁻¹) ^ 3 := by ring
  · rw [isUnit_iff_ne_zero]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · -- the `C`-coordinate
      refine mul_ne_zero ?_ (inv_ne_zero hs0)
      rw [root_sq_sub_one_coords F]
      exact ne_zero_of_coord_one_ne_zero (by simp)
    · -- the coefficient `a₃`
      intro h
      have hkey : s ^ 2 * (-3 * ((ze ^ 2 - 1) * s⁻¹) ^ 2 - s⁻¹
          - 3 * s⁻¹ * ((ze ^ 2 - 1) * s⁻¹))
          = -3 * (ze ^ 2 - 1) ^ 2 - s - 3 * (ze ^ 2 - 1) := by
        field_simp
      rw [h, mul_zero] at hkey
      have hcoord : -3 * (ze ^ 2 - 1) ^ 2 - s - 3 * (ze ^ 2 - 1)
          = algebraMap F (Extension F) (-(3 + P))
            + algebraMap F (Extension F) (-6) * ze := by
        simp only [map_neg, map_add, map_ofNat, hs]
        linear_combination (-3 * (ze ^ 2 - ze - 1)) * hrel
      rw [hcoord] at hkey
      exact ne_zero_of_coord_one_ne_zero (a := -(3 + P)) (b := (-6 : F))
        (by simpa using! h6) hkey.symm
    · -- the smoothness factor
      intro h
      have hkey : s ^ 3 * ((3 * ((ze ^ 2 - 1) * s⁻¹) - 1) ^ 3
          - 27 * (-3 * ((ze ^ 2 - 1) * s⁻¹) ^ 2 - s⁻¹
              - 3 * s⁻¹ * ((ze ^ 2 - 1) * s⁻¹)))
          = (3 * (ze ^ 2 - 1) - s) ^ 3
            + 27 * s * (3 * (ze ^ 2 - 1) ^ 2 + 3 * (ze ^ 2 - 1) + s) := by
        field_simp
        ring
      rw [h, mul_zero] at hkey
      have hw : ze ^ 2 - 1 = -ze - 2 := by linear_combination hrel
      rw [hw] at hkey
      have hcoord : (3 * (-ze - 2) - s) ^ 3
          + 27 * s * (3 * (-ze - 2) ^ 2 + 3 * (-ze - 2) + s)
          = algebraMap F (Extension F) (-P ^ 3 + 9 * P ^ 2 - 81)
            + algebraMap F (Extension F) (-9 * P ^ 2 + 81 * P - 162) * ze := by
        simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hs]
        linear_combination (-27 : Extension F) * hze3 + (-162 + 54 * s) * hze2
      rw [hcoord] at hkey
      exact ne_zero_of_coord_one_ne_zero (a := -P ^ 3 + 9 * P ^ 2 - 81)
        (b := -9 * P ^ 2 + 81 * P - 162) hbeta hkey.symm

end Point

/-! ## 2. Affine bookkeeping -/

section Affine

open scoped TensorProduct

/-- If `Spec g` factors through `Spec h` by an endomorphism `v` of `Spec R`,
then `g` factors through `h` by a ring map.  This is fullness of `Spec` on
affine schemes, in the only form used below; it avoids having to identify `v`
itself. -/
theorem exists_ringHom_of_specMap_comp {R S : CommRingCat.{0}} (g h : R ⟶ S)
    (v : Spec R ⟶ Spec R) (hv : Spec.map g = Spec.map h ≫ v) :
    ∃ w : R ⟶ R, g = w ≫ h := by
  refine ⟨(Scheme.ΓSpecIso R).inv ≫ v.appTop ≫ (Scheme.ΓSpecIso R).hom, ?_⟩
  have h1 : (Spec.map g).appTop ≫ (Scheme.ΓSpecIso S).hom
      = (Scheme.ΓSpecIso R).hom ≫ g := Scheme.ΓSpecIso_naturality g
  have h2 : (Spec.map h).appTop ≫ (Scheme.ΓSpecIso S).hom
      = (Scheme.ΓSpecIso R).hom ≫ h := Scheme.ΓSpecIso_naturality h
  have h3 : (Spec.map h ≫ v).appTop = v.appTop ≫ (Spec.map h).appTop :=
    Scheme.Hom.comp_appTop _ _
  rw [hv, h3] at h1
  calc g = (Scheme.ΓSpecIso R).inv ≫ ((Scheme.ΓSpecIso R).hom ≫ g) := by simp
    _ = (Scheme.ΓSpecIso R).inv ≫
        ((v.appTop ≫ (Spec.map h).appTop) ≫ (Scheme.ΓSpecIso S).hom) := by rw [h1]
    _ = ((Scheme.ΓSpecIso R).inv ≫ v.appTop ≫ (Scheme.ΓSpecIso R).hom) ≫ h := by
        simp only [Category.assoc, h2]

/-- The generic-fibre projection of the level-three model, read through the
generic-fibre identification `genericFibreIso`, is the spectrum of the
structure map `CoordinateRing O → CoordinateRing K` of coordinate algebras. -/
theorem genericFibreProj_eq_specCoordMap (O : Type) [CommRing O] :
    ICMGeometry.genericFibreProj (structureMorphism O)
      = (genericFibreIso O).hom ≫
          Spec.map (CommRingCat.ofHom (coordMap O (FractionRing O))) := by
  have hring : ∀ a : CoordinateRing O,
      (Algebra.TensorProduct.includeLeftRingHom :
          CoordinateRing O →+* (CoordinateRing O ⊗[O] FractionRing O)) a
        = (genericAlgEquiv O).symm (coordMap O (FractionRing O) a) :=
    fun a => ((genericAlgEquiv O).symm.commutes a).symm
  have hmap : (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          CoordinateRing O →+* (CoordinateRing O ⊗[O] FractionRing O)))
      = CommRingCat.ofHom (coordMap O (FractionRing O)) ≫
          CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom := by
    ext a
    exact hring a
  have hfst : ICMGeometry.genericFibreProj (structureMorphism O)
      = pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))))
          (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) := rfl
  rw [hfst, ← pullbackSpecIso_hom_fst O (CoordinateRing O) (FractionRing O), hmap,
    Spec.map_comp]
  show (pullbackSpecIso O (CoordinateRing O) (FractionRing O)).hom ≫
      Spec.map (CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (coordMap O (FractionRing O))) = _
  show _ = ((pullbackSpecIso O (CoordinateRing O) (FractionRing O)).hom ≫
      Spec.map (CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (coordMap O (FractionRing O)))
  simp only [Category.assoc]

/-- The comparison map of level-three coordinate algebras sends the coordinate
`B` to the coordinate `B`. -/
theorem coordMap_b (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S] :
    coordMap R S (StandardModularIntegralLevelThree.b R)
      = StandardModularIntegralLevelThree.b S := by
  show coordMap R S (algebraMap (AffineRing R) (CoordinateRing R) (bBase R)) = _
  rw [← RingHom.comp_apply, coordMap_comp, RingHom.comp_apply, affMap_bBase]
  rfl

end Affine

/-! ## 3. A non-integral generic point refutes the extension property -/

section Refutation

variable (O : Type) [CommRing O]

/-- **The extension property forces descent of every `K`-endomorphism of the
generic level-three algebra.**

The test scheme is the level-three model itself, which is smooth over `O` and
hence healthy regular by the Faltings clause `healthy_of_smooth` carried by
every `ICMGeometry.HealthyRegularTestClass`.  Thus a `K`-algebra endomorphism
`φ` of the generic coordinate algebra defines a `K`-morphism of generic fibres,
which the extension property extends to an `O`-morphism of models; taking
global sections, `φ` must carry the image of `CoordinateRing O` into itself. -/
theorem exists_descent_of_hasExtensionProperty
    (T : ICMGeometry.HealthyRegularTestClass O)
    (φ : CommRingCat.of (CoordinateRing (FractionRing O)) ⟶
      CommRingCat.of (CoordinateRing (FractionRing O)))
    (hφK : (CommRingCat.ofHom
        (algebraMap (FractionRing O) (CoordinateRing (FractionRing O)))) ≫ φ
      = CommRingCat.ofHom (algebraMap (FractionRing O) (CoordinateRing (FractionRing O))))
    (hEP : ICMGeometry.HasExtensionProperty T (structureMorphism O)) :
    ∃ w : CoordinateRing O →+* CoordinateRing O, ∀ x : CoordinateRing O,
      φ.hom (coordMap O (FractionRing O) x) = coordMap O (FractionRing O) (w x) := by
  have hGover : (genericFibreIso O).hom ≫ genericStructureMorphism O
      = ICMGeometry.genericFibreStruct (structureMorphism O) := genericFibreIso_over O
  have h1 : Spec.map φ ≫ genericStructureMorphism O = genericStructureMorphism O := by
    show Spec.map φ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (FractionRing O) (CoordinateRing (FractionRing O)))) = _
    rw [← Spec.map_comp, hφK]
    rfl
  have hustruct : ((genericFibreIso O).hom ≫ Spec.map φ ≫ (genericFibreIso O).inv)
        ≫ ICMGeometry.genericFibreStruct (structureMorphism O)
      = ICMGeometry.genericFibreStruct (structureMorphism O) := by
    rw [← hGover]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h1]
  obtain ⟨v, hv, hvu⟩ := hEP.exists_extension (structureMorphism O)
    (T.healthy_of_smooth _ (smooth_structureMorphism O)) _ hustruct
  have hproj := ICMGeometry.genericFibreMap_proj v hv
  rw [hvu, genericFibreProj_eq_specCoordMap O] at hproj
  have hcancel : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (coordMap O (FractionRing O)))
      = Spec.map (CommRingCat.ofHom (coordMap O (FractionRing O))) ≫ v := by
    refine (Iso.cancel_iso_hom_left (genericFibreIso O) _ _).mp ?_
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using! hproj
  rw [← Spec.map_comp] at hcancel
  obtain ⟨w, hw⟩ := exists_ringHom_of_specMap_comp
    (CommRingCat.ofHom (coordMap O (FractionRing O)) ≫ φ)
    (CommRingCat.ofHom (coordMap O (FractionRing O))) v hcancel
  refine ⟨w.hom, fun x => ?_⟩
  exact congrArg (fun m : CommRingCat.of (CoordinateRing O) ⟶
    CommRingCat.of (CoordinateRing (FractionRing O)) => m.hom x) hw

/-- **A point of the generic level-three curve whose coordinate `B` is not
integral refutes the extension property** [Va3, 3.2.3 3)] of the integral
level-three model over `O`, for **every** admissible test class. -/
theorem not_hasExtensionProperty_of_nonintegral_point
    (T : ICMGeometry.HealthyRegularTestClass O)
    (bb cc : CoordinateRing (FractionRing O))
    (hrel : bb ^ 3 = (bb + cc) ^ 3)
    (hd : IsUnit (cc * (-3 * cc ^ 2 - bb - 3 * bb * cc) *
      ((3 * cc - 1) ^ 3 - 27 * (-3 * cc ^ 2 - bb - 3 * bb * cc))))
    (hnot : ∀ x : CoordinateRing O, coordMap O (FractionRing O) x ≠ bb) :
    ¬ ICMGeometry.HasExtensionProperty T (structureMorphism O) := by
  intro hEP
  obtain ⟨w, hw⟩ := exists_descent_of_hasExtensionProperty O T
    (CommRingCat.ofHom (evalCoordinate bb cc hrel hd).toRingHom)
    (by
      ext x
      exact (evalCoordinate bb cc hrel hd).commutes x)
    hEP
  refine hnot (w (StandardModularIntegralLevelThree.b O)) ?_
  have hb := hw (StandardModularIntegralLevelThree.b O)
  rw [← hb]
  show (evalCoordinate bb cc hrel hd)
    (coordMap O (FractionRing O) (StandardModularIntegralLevelThree.b O)) = bb
  rw [coordMap_b, evalCoordinate_b]

/-- The point of §1, pushed into the generic level-three coordinate algebra
along the cyclotomic structure map `ζ ↦ B/(B+C)`. -/
theorem exists_coordinate_point (F : Type) [Field F] [Fact (Irreducible (polynomial F))]
    (P : F) (hP : P ≠ 0) (h6 : (6 : F) ≠ 0)
    (hbeta : -9 * P ^ 2 + 81 * P - 162 ≠ 0) :
    ∃ bb cc : CoordinateRing F, algebraMap F (CoordinateRing F) P * bb = 1 ∧
      bb ^ 3 = (bb + cc) ^ 3 ∧
      IsUnit (cc * (-3 * cc ^ 2 - bb - 3 * bb * cc) *
        ((3 * cc - 1) ^ 3 - 27 * (-3 * cc ^ 2 - bb - 3 * bb * cc))) := by
  obtain ⟨b0, c0, h1, h2, h3⟩ := exists_levelThreePoint_inverse F P hP h6 hbeta
  refine ⟨cycMap F b0, cycMap F c0, ?_, ?_, ?_⟩
  · rw [← (cycMap F).commutes P, ← map_mul, h1, map_one]
  · rw [← map_add, ← map_pow, ← map_pow, h2]
  · have hpush : cycMap F (c0 * (-3 * c0 ^ 2 - b0 - 3 * b0 * c0) *
        ((3 * c0 - 1) ^ 3 - 27 * (-3 * c0 ^ 2 - b0 - 3 * b0 * c0)))
        = cycMap F c0 * (-3 * cycMap F c0 ^ 2 - cycMap F b0 - 3 * cycMap F b0 * cycMap F c0) *
          ((3 * cycMap F c0 - 1) ^ 3
            - 27 * (-3 * cycMap F c0 ^ 2 - cycMap F b0 - 3 * cycMap F b0 * cycMap F c0)) := by
      simp only [map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one]
    rw [← hpush]
    exact h3.map (cycMap F)

end Refutation

/-! ## 4. The fixed modular boundary: the level-three extension property is false -/

section Modular

open ModularCurveLiteralSemantics StandardModularIntegralLevelThreeProduction
open StandardModularLevelThreeGenericScheme StandardModularLevelThreeIntegrallyClosed

variable (p : ℕ) (hp : p.Prime)

/-- The fraction field of the modular reflex-prime local ring has
characteristic zero: it embeds into `ℚ`. -/
theorem charZero_fractionRing :
    CharZero (FractionRing ((basePrime p hp).localRing)) :=
  (genericBaseToRat p hp).charZero

/-- `X²+X+1` is irreducible over the fraction field of the modular reflex-prime
local ring, which therefore carries no cube root of unity: the field embeds
into `ℚ`, and `X²+X+1` has no rational root. -/
theorem irreducible_polynomial_fractionRing :
    Irreducible (polynomial (FractionRing ((basePrime p hp).localRing))) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [Finset.mem_Icc, degree]
    exact ⟨by norm_num, by norm_num⟩
  · intro x hx
    have hx' : x ^ 2 + x + 1 = 0 := by
      simpa [polynomial, Polynomial.IsRoot] using! hx
    have := congrArg (genericBaseToRat p hp) hx'
    simp only [map_add, map_pow, map_one, map_zero] at this
    exact StandardModularComponentField.no_rational_root _ this

/-- `p` is not a unit of the modular reflex-prime local ring. -/
theorem not_isUnit_p_localRing : ¬ IsUnit ((p : ℕ) : (basePrime p hp).localRing) := by
  intro hu
  haveI : IsLocalization.AtPrime (IntLocalizedAt p hp) (intPrimeIdeal p hp) := by
    show IsLocalization ((intPrimeIdeal p hp).primeCompl) (IntLocalizedAt p hp)
    rw [← intPrimeCompl_eq_primeCompl]
    infer_instance
  have h1 : IsUnit ((p : ℕ) : IntLocalizedAt p hp) := by
    have := hu.map (modularBasePrimeRingEquiv p hp)
    rwa [map_natCast] at this
  have h2 : IsUnit ((algebraMap ℤ (IntLocalizedAt p hp)) ((p : ℕ) : ℤ)) := by
    rw [map_natCast]
    exact h1
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (IntLocalizedAt p hp) (intPrimeIdeal p hp)] at h2
  exact h2 (Ideal.mem_span_singleton_self _)

/-- `p` is not a unit of the fixed integral fine level-three coordinate
algebra: the structure morphism of the model is surjective, so some prime of
the coordinate algebra lies over a maximal ideal containing `p`. -/
theorem not_isUnit_p_coordinateRing (five_le_p : 5 ≤ p) :
    ¬ IsUnit (algebraMap ((basePrime p hp).localRing)
      (CoordinateRing ((basePrime p hp).localRing)) ((p : ℕ) : (basePrime p hp).localRing)) := by
  intro hu
  have hne : (Ideal.span {((p : ℕ) : (basePrime p hp).localRing)}) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_p_localRing p hp
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  haveI : m.IsPrime := hm.isPrime
  obtain ⟨Q, hQ⟩ := StandardModularIntegralLevelThreeFibre.surjective_comap_of_isUnit_three
    ((basePrime p hp).localRing) (three_isUnit p hp five_le_p) ⟨m, inferInstance⟩
  have hpm : ((p : ℕ) : (basePrime p hp).localRing) ∈ m :=
    hle (Ideal.mem_span_singleton_self _)
  have hcomap : Ideal.comap (algebraMap ((basePrime p hp).localRing)
      (CoordinateRing ((basePrime p hp).localRing))) Q.asIdeal = m :=
    congrArg PrimeSpectrum.asIdeal hQ
  rw [← hcomap] at hpm
  exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hpm hu)

/-- **The extension property [Va3, 3.2.3 3)] fails for the fixed integral fine
level-three model**, for every admissible test class of healthy regular
schemes and every `p ≥ 5`.

The witness is the point `B = 1/p`, `C = (ζ²-1)/p` of the generic fine
level-three curve of §1: it is a genuine point of the modular curve (an
elliptic curve with full ordered level-three structure over a quadratic
cyclotomic extension of the generic base), but its `B`-coordinate is not
integral — in modular terms, the elliptic curve has multiplicative, not good,
reduction at `v`, which is possible because full level-three structure only
forces semistable reduction. -/
theorem not_hasExtensionProperty_modularIntegralLevelThreeModel (five_le_p : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    ¬ ICMGeometry.HasExtensionProperty T
      (modularIntegralLevelThreeModel p hp).structureMorphism := by
  haveI := charZero_fractionRing p hp
  haveI : Fact (Irreducible (polynomial (FractionRing ((basePrime p hp).localRing)))) :=
    ⟨irreducible_polynomial_fractionRing p hp⟩
  set O := (basePrime p hp).localRing
  set K := FractionRing O
  set P : K := algebraMap O K ((p : ℕ) : O) with hP
  have hPcast : P = ((p : ℕ) : K) := by rw [hP, map_natCast]
  have hp0 : (p : ℕ) ≠ 0 := hp.ne_zero
  have hPne : P ≠ 0 := by
    rw [hPcast, Ne, Nat.cast_eq_zero]
    exact hp0
  have h6 : (6 : K) ≠ 0 := by norm_num
  have hp3 : P - 3 ≠ 0 := by
    rw [hPcast, sub_ne_zero, Ne, show ((3 : K)) = ((3 : ℕ) : K) by norm_num,
      Nat.cast_inj]
    omega
  have hp6 : P - 6 ≠ 0 := by
    rw [hPcast, sub_ne_zero, Ne, show ((6 : K)) = ((6 : ℕ) : K) by norm_num,
      Nat.cast_inj]
    intro h
    rw [h] at hp
    norm_num at hp
  have hbeta : -9 * P ^ 2 + 81 * P - 162 ≠ 0 := by
    have hfac : -9 * P ^ 2 + 81 * P - 162 = -9 * ((P - 3) * (P - 6)) := by ring
    rw [hfac]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hp3 hp6)
  obtain ⟨bb, cc, hinv, hrel, hd⟩ := exists_coordinate_point K P hPne h6 hbeta
  refine not_hasExtensionProperty_of_nonintegral_point O T bb cc hrel hd ?_
  intro x hx
  -- an integral `B`-coordinate would make `p` a unit of the coordinate algebra
  apply not_isUnit_p_coordinateRing p hp five_le_p
  have hinj : Function.Injective (coordMap O K) := by
    haveI := (modular_isIntegrallyClosed_coordinateRing p hp five_le_p).1
    haveI := isLocalization_coordinateRing O (nonZeroDivisors O) K
    exact IsLocalization.injective (CoordinateRing K) (algebraMapSubmonoid_le p hp five_le_p)
  have hone : algebraMap O (CoordinateRing O) ((p : ℕ) : O) * x = 1 := by
    apply hinj
    rw [map_mul, map_one, coordMap_algebraMap, hx, ← hP, hinv]
  exact IsUnit.of_mul_eq_one x hone

/-- **The retained premise of the fixed modular production is false.**

`StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty` is
not satisfiable, for any test class. -/
theorem not_va3LevelThreeExtensionProperty (five_le_p : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    ¬ Va3LevelThreeExtensionProperty p hp T := by
  intro h
  exact not_hasExtensionProperty_modularIntegralLevelThreeModel p hp five_le_p T
    h.hasExtensionProperty

/-- **The fixed integral fine level-three model is not an integral canonical
model** of the fixed rational fine level-three modular scheme, for any test
class, any generic structure morphism and any generic-fibre identification.

This is not a defect of the model but of the *level*: Vasiu's extension
property [Va3, 3.2.3 3), 6)] is a property of the pro-étale limit over all
prime-to-`p` levels, and full level-three structure alone forces only
semistable, not good, reduction. -/
theorem not_isIntegralCanonicalModel_levelThreeModel (five_le_p : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase ((basePrime p hp).localRing))
    (e : ICMGeometry.genericFibre (modularIntegralLevelThreeModel p hp).structureMorphism ≅ X) :
    ¬ ICMGeometry.IsIntegralCanonicalModel T
      (modularIntegralLevelThreeModel p hp).structureMorphism xK e := by
  intro h
  exact not_hasExtensionProperty_modularIntegralLevelThreeModel p hp five_le_p T
    h.extensionProperty

end Modular

end StandardModularLevelThreeNoExtensionProperty
end VasiuICM
