import RequestProject.Vasiu.StandardModularAdelicPeriodEquivalence
import RequestProject.Vasiu.StandardModularVa3GeometricBase
import RequestProject.Crystalline.ModuleVectorGroup

/-!
# The fixed level-three modular scheme as a generic scheme over Va3's base

The project already proves the exact point-valued principal-level comparison
`StandardModularPeriodUniformization.modularPrincipalThreePeriodEquiv`: the
complex points of the fixed fine level-three coordinate ring, as `ℚ`-algebra
maps into `ℂ`, are in bijection with the actual adelic double quotient at the
exact production index `H_p K^p(3)`.  That statement is about `ℚ`-algebra maps,
not about the scheme; this module upgrades it to the scheme, and puts the
fixed scheme over the arithmetic base of Va3 6.2.3.

* `rationalComplexPointsAlgEquiv` — for every commutative `ℚ`-algebra `R`, the
  complex points of `Spec R` *over* `Spec ℚ` are exactly the `ℚ`-algebra maps
  `R → ℂ`.  This is the `Γ`–`Spec` adjunction together with the observation
  that the structure triangle over `Spec ℚ` is precisely `ℚ`-linearity.
* `fineLevelThreeComplexUniformization` — consequently the fixed fine
  level-three scheme carries an actual
  `CanonicalShimuraModel.ComplexUniformization` at the exact index
  `H_p K^p(3)`.  This is a *constructed* uniformization of an *already fixed*
  scheme: the caller chooses nothing, in particular no scheme.
* `genericBaseToRat`, `ratToGenericBase` — the modular reflex-prime generic
  base `Spec Frac(O)` is `Spec ℚ`-receiving: `Frac(O) ↪ ℚ` (indeed an
  isomorphism onto `ℚ`, though only the map is used).
* `fixedGenericStructureMorphism` — the fixed level-three scheme as an actual
  scheme over `ICMGeometry.genericBase (basePrime p hp).localRing`, the base
  over which `GenericShimuraVariety` is indexed.
* `fixedGenericShimuraVariety` — the resulting `GenericShimuraVariety` at the
  fixed modular reflex prime, whose carrier is the fixed level-three scheme.
  Its only argument is the healthy-regular test class of the *arithmetic base*
  (base data, independent of any Shimura variety); no scheme may be chosen.

What is deliberately *not* claimed.  This does not replace
`ModelGeometryBoundary.genericShimuraVariety` inside the production transfer
datum: that datum is indexed by a boundary supplying a generic variety for
every group and level, and rewiring it is a separate step.  Nor is any
canonical-model theorem asserted: Hecke equivariance, reciprocity at all
special points, and uniqueness are not proved here, and no moduli
characterization of the level-three family is claimed.  What is achieved is
that, at the exact production index, an actual fixed scheme over the actual
arithmetic base carries the proved complex uniformization.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularLevelThreeGenericScheme

open ModuleVectorGroup CanonicalShimuraModel

/-! ## Complex points of an affine `ℚ`-scheme over `Spec ℚ` -/

section Affine

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The affine `ℚ`-scheme `Spec R`, as an object over `Spec ℚ`. -/
abbrev specOverRat : RationalScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))

/-- Complex points of `Spec R` are ring maps `R → ℂ` (`Γ`–`Spec`). -/
def complexPointsRingEquiv :
    (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of R)) ≃
      (CommRingCat.of R ⟶ CommRingCat.of ℂ) :=
  (specHomEquiv (Spec (CommRingCat.of ℂ)) (CommRingCat.of R)).trans
    (Iso.homCongr (Iso.refl _) (Scheme.ΓSpecIso (CommRingCat.of ℂ)))

/-- Lying over `Spec ℚ` is exactly `ℚ`-linearity of the corresponding ring
map. -/
theorem over_iff (x : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of R)) :
    x ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) = complexToRationalBase ↔
      CommRingCat.ofHom (algebraMap ℚ R) ≫ complexPointsRingEquiv R x =
        CommRingCat.ofHom (algebraMap ℚ ℂ) := by
  have hx : specHomEquiv (Spec (CommRingCat.of ℂ)) (CommRingCat.of ℚ)
      (x ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) =
      CommRingCat.ofHom (algebraMap ℚ R) ≫
        specHomEquiv (Spec (CommRingCat.of ℂ)) (CommRingCat.of R) x :=
    specHomEquiv_comp_specMap x _
  have hid : specHomEquiv (Spec (CommRingCat.of ℂ)) (CommRingCat.of ℂ)
      (𝟙 (Spec (CommRingCat.of ℂ))) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    show (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of ℂ))) = _
    simp
  have hc : specHomEquiv (Spec (CommRingCat.of ℂ)) (CommRingCat.of ℚ)
      complexToRationalBase =
      CommRingCat.ofHom (algebraMap ℚ ℂ) ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    have h := specHomEquiv_comp_specMap
      (X := Spec (CommRingCat.of ℂ))
      (𝟙 (Spec (CommRingCat.of ℂ))) (CommRingCat.ofHom (algebraMap ℚ ℂ))
    rw [Category.id_comp, hid] at h
    exact h
  constructor
  · intro h
    have := congrArg
      (specHomEquiv (Spec (CommRingCat.of ℂ)) (CommRingCat.of ℚ)) h
    rw [hx, hc] at this
    have h2 := congrArg (fun f => f ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) this
    simpa [complexPointsRingEquiv, Iso.homCongr, Category.assoc] using h2
  · intro h
    apply (specHomEquiv (Spec (CommRingCat.of ℂ)) (CommRingCat.of ℚ)).injective
    rw [hx, hc]
    have h2 := congrArg (fun f => f ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv) h
    simpa [complexPointsRingEquiv, Iso.homCongr, Category.assoc] using h2

/-- **Complex points of `Spec R` over `Spec ℚ` are the `ℚ`-algebra maps
`R → ℂ`.** -/
def rationalComplexPointsAlgEquiv :
    RationalComplexPoints (specOverRat R) ≃ (R →ₐ[ℚ] ℂ) where
  toFun x :=
    { (complexPointsRingEquiv R x.1).hom with
      commutes' := fun q => by
        have h := (over_iff R x.1).mp x.2
        exact congrArg (fun f => (CommRingCat.Hom.hom f) q) h }
  invFun f :=
    ⟨(complexPointsRingEquiv R).symm (CommRingCat.ofHom f.toRingHom), by
      show (complexPointsRingEquiv R).symm (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) = complexToRationalBase
      rw [over_iff]
      rw [Equiv.apply_symm_apply]
      ext q
      exact f.commutes q⟩
  left_inv x := by
    apply Subtype.ext
    apply (complexPointsRingEquiv R).injective
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv f := by
    apply AlgHom.ext
    intro r
    change ((complexPointsRingEquiv R)
      ((complexPointsRingEquiv R).symm (CommRingCat.ofHom f.toRingHom))).hom r = f r
    rw [Equiv.apply_symm_apply]
    rfl

end Affine

/-! ## The fixed level-three scheme with its proved complex uniformization -/

open StandardModularFineLevelThreeScheme ModularCurveShimura
open StandardModularPeriodUniformization

/-- **The fixed fine level-three scheme has an actual complex uniformization
at the exact production index `H_p K^p(3)`.**

The point-valued equivalence `modularPrincipalThreePeriodEquiv` identifies the
adelic double quotient at that index with the `ℚ`-algebra maps of the fixed
level-three coordinate ring into `ℂ`; the affine comparison above turns those
into the complex points of the fixed scheme over `Spec ℚ`.  The scheme is
fixed before the statement is made: the caller supplies nothing. -/
def fineLevelThreeComplexUniformization (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ComplexUniformization
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup
      StandardModularFineLevelThreeScheme.scheme where
  equiv := (modularPrincipalThreePeriodEquiv p hp hp5).trans
    (rationalComplexPointsAlgEquiv CoordinateRing).symm

/-! ## The fixed scheme over Va3's arithmetic generic base -/

open ModularCurveLiteralSemantics StandardModularVa3ComparisonBase
open StandardModularVa3ReflexGaloisBase StandardModularIntegralComponentBase

variable (p : ℕ)

/-- The modular reflex-prime local ring embeds into `ℚ`. -/
def localRingToRat (hp' : p.Prime) : (basePrime p hp').localRing →+* ℚ :=
  (intLocalizedAtToRat p hp').comp (modularBasePrimeRingEquiv p hp').toRingHom

theorem localRingToRat_injective (hp' : p.Prime) :
    Function.Injective (localRingToRat p hp') :=
  (intLocalizedAt_algebraMap_injective p hp').comp
    (modularBasePrimeRingEquiv p hp').injective

/-- The fraction field of the modular reflex-prime local ring maps to `ℚ`. -/
def genericBaseToRat (hp' : p.Prime) :
    FractionRing ((basePrime p hp').localRing) →+* ℚ :=
  fractionRingLift (localRingToRat p hp') (localRingToRat_injective p hp')

/-- Hence `Spec ℚ` is a scheme over Va3's generic base at the modular reflex
prime. -/
def ratToGenericBase (hp' : p.Prime) :
    Spec (CommRingCat.of ℚ) ⟶ ICMGeometry.genericBase ((basePrime p hp').localRing) :=
  Spec.map (CommRingCat.ofHom (genericBaseToRat p hp'))

/-- **The fixed level-three scheme, over the arithmetic generic base of Va3
6.2.3 at the modular reflex prime.**  This is the structure morphism a
`GenericShimuraVariety` at that prime must carry. -/
def fixedGenericStructureMorphism (hp' : p.Prime) :
    StandardModularFineLevelThreeScheme.scheme.left ⟶
      ICMGeometry.genericBase ((basePrime p hp').localRing) :=
  StandardModularFineLevelThreeScheme.scheme.hom ≫ ratToGenericBase p hp'

/-- **The fixed modular generic scheme.**

A `GenericShimuraVariety` at the fixed modular reflex prime whose carrier is
the fixed fine level-three scheme and whose structure morphism is the fixed
one above.  The single argument is the healthy-regular test class of the
arithmetic base — data about `Spec O_(v)` alone — so no scheme, and no
Shimura-variety-valued function, is chosen by the caller. -/
def fixedGenericShimuraVariety (hp' : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp') where
  testClass := T
  carrier := StandardModularFineLevelThreeScheme.scheme.left
  structureMorphism := fixedGenericStructureMorphism p hp'

@[simp]
theorem fixedGenericShimuraVariety_carrier (hp' : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    (fixedGenericShimuraVariety p hp' T).carrier =
      StandardModularFineLevelThreeScheme.scheme.left := rfl

@[simp]
theorem fixedGenericShimuraVariety_structureMorphism (hp' : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    (fixedGenericShimuraVariety p hp' T).structureMorphism =
      fixedGenericStructureMorphism p hp' := rfl

/-- The fixed generic scheme is the one carrying the proved complex
uniformization at the exact production index: its carrier is the carrier of
the fine level-three scheme, on which `fineLevelThreeComplexUniformization` is
constructed. -/
theorem fixedGenericShimuraVariety_carrier_hasComplexUniformization
    (hp' : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    (fixedGenericShimuraVariety p hp' T).carrier =
        StandardModularFineLevelThreeScheme.scheme.left ∧
      Nonempty (ComplexUniformization
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp'
          (ModularPrincipalLevelIndex.three p hp' hp5)).subgroup
        StandardModularFineLevelThreeScheme.scheme) :=
  ⟨rfl, ⟨fineLevelThreeComplexUniformization p hp' hp5⟩⟩

end StandardModularLevelThreeGenericScheme
end VasiuICM
