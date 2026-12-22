import RequestProject.Vasiu.StandardModularLevelThreeNotGeometricallyConnected

/-!
# The `ℚ`-level component hypothesis of the fixed modular boundary is vacuous

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`.

`RequestProject/Conditional/Va3ComponentGeometricConnectedness.lean` provides two
convenience producers of Va3's component-comparison package,
`Va3GenericComponentComparison.ofGeometricallyConnected` and
`...ofGeometricallyConnectedOfIsIso`.  Both require the caller to supply

> `hC : geometrically ConnectedSpace (C.inclusion ≫ structureMorphism)`

for the selected component of the *target* generic Shimura variety over the
*target reflex base*.  At the fixed modular boundary the target generic Shimura
variety is the fixed fine level-three modular scheme, and the target reflex base
is `Spec Frac(O_(v))`.  This module proves that no such `hC` exists:

* `genericBaseToRat_bijective`, `ratToGenericBase_isIso` — the modular
  reflex-prime generic base is *canonically* `Spec ℚ`: the fraction field of
  `O_(v)` maps isomorphically onto `ℚ` (it is a field mapping injectively into
  `ℚ`, and every ring homomorphism `ℚ → ℚ` is the identity);
* `not_geometricallyConnected_fixedGenericStructureMorphism` — hence no
  represented connected component of the fixed generic Shimura variety of the
  fixed modular boundary is geometrically connected over the modular generic
  base;
* `fixedGenericShimuraVariety_component_clause_vacuous` — the two facts
  packaged as the audit conclusion.

Consequently `M1Production.fixedModularVa3GenericComponentComparison` has an
unsatisfiable hypothesis at the modular production index, and Va3's component
clause has to be taken where Va3 states it — over `K₀`, where the repository
proves it (`StandardModularVa3K0ComponentConnectedness`).  This is the second
half of the hostile audit of the fixed boundary: the first half
(`StandardModularFixedBoundaryLevelAudit`) shows that the boundary collapses
mathematically distinct Shimura data, and this half shows that the `C`-producer
built on top of it cannot be instantiated at all.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularLevelThreeGenericScheme

open ModularCurveLiteralSemantics StandardModularFineLevelThreeScheme
open StandardModularVa3ComparisonBase StandardModularLevelThreeGenericComponent

/-! ## The modular generic base is canonically `Spec ℚ` -/

variable (p : ℕ)

/-- **The fraction field of the modular reflex-prime local ring maps *onto*
`ℚ`.**

`genericBaseToRat` is a homomorphism of a field into `ℚ`, so it is injective;
it is also surjective, because the composite `ℚ → Frac(O_(v)) → ℚ` is the
unique ring endomorphism of `ℚ`, namely the identity. -/
theorem genericBaseToRat_surjective (hp' : p.Prime) :
    Function.Surjective (genericBaseToRat p hp') := by
  haveI : CharZero (FractionRing ((basePrime p hp').localRing)) :=
    (genericBaseToRat p hp').charZero
  intro q
  refine ⟨Rat.castHom (FractionRing ((basePrime p hp').localRing)) q, ?_⟩
  have h : (genericBaseToRat p hp').comp
      (Rat.castHom (FractionRing ((basePrime p hp').localRing))) = RingHom.id ℚ :=
    Subsingleton.elim _ _
  exact congrArg (fun g : ℚ →+* ℚ => g q) h

theorem genericBaseToRat_bijective (hp' : p.Prime) :
    Function.Bijective (genericBaseToRat p hp') :=
  ⟨(genericBaseToRat p hp').injective, genericBaseToRat_surjective p hp'⟩

/-- The resulting ring isomorphism `Frac(O_(v)) ≃+* ℚ`. -/
def genericBaseRatEquiv (hp' : p.Prime) :
    FractionRing ((basePrime p hp').localRing) ≃+* ℚ :=
  RingEquiv.ofBijective _ (genericBaseToRat_bijective p hp')

/-- **The modular generic base is canonically `Spec ℚ`.**  The structure
morphism `Spec ℚ ⟶ ICMGeometry.genericBase O_(v)` used throughout the modular
specialization is an isomorphism of schemes. -/
instance ratToGenericBase_isIso (hp' : p.Prime) : IsIso (ratToGenericBase p hp') := by
  have hring : IsIso (CommRingCat.ofHom (genericBaseToRat p hp')) := by
    refine ⟨CommRingCat.ofHom ((genericBaseRatEquiv p hp').symm : ℚ →+* _), ?_, ?_⟩
    · ext x
      exact (genericBaseRatEquiv p hp').symm_apply_apply x
    · ext x
      exact (genericBaseRatEquiv p hp').apply_symm_apply x
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (genericBaseToRat p hp'))))

/-! ## No component of the fixed generic Shimura variety is geometrically
connected over the modular generic base -/

variable {p}
variable [hpf : Fact p.Prime]

/-- **The `hC` clause of the fixed modular `C`-producer is unsatisfiable.**

Informal source: the geometric-connectedness clause of Va3 Lemma 6.2.3, line
4712, which Va3 states over `K₀` and not over the target reflex field.

At the fixed modular boundary the generic Shimura variety at the modular reflex
prime is the fixed fine level-three modular scheme, and its structure morphism
is the composite of `Spec CoordinateRing ⟶ Spec ℚ` with the isomorphism
`Spec ℚ ≅ ICMGeometry.genericBase O_(v)`.  Geometric connectedness is invariant
under postcomposition with an isomorphism, so the clause over the modular
generic base is equivalent to the clause over `ℚ`, which
`StandardModularLevelThreeGenericComponent.not_geometricallyConnected_of_component`
refutes. -/
theorem not_geometricallyConnected_fixedGenericStructureMorphism (hp3 : p ≠ 3)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hpf.out).localRing))
    (C : SchemeConnectedComponent
      (fixedGenericShimuraVariety p hpf.out T).carrier) :
    ¬ geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ (fixedGenericShimuraVariety p hpf.out T).structureMorphism) := by
  intro hgeo
  have hgeo' : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      ((C.inclusion ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)) ≫
        ratToGenericBase p hpf.out) ≫ inv (ratToGenericBase p hpf.out)) :=
    MorphismProperty.RespectsIso.postcomp
      (P := geometrically (fun Z : Scheme.{0} => ConnectedSpace Z))
      (inv (ratToGenericBase p hpf.out)) _ hgeo
  refine not_geometricallyConnected_of_component (p := p) hp3 C ?_
  simpa using! hgeo'

/-- **The audit conclusion for the component clause.**

At the fixed modular boundary the generic base is canonically `Spec ℚ`, and no
represented connected component of the fixed generic Shimura variety is
geometrically connected over it.  Hence the hypothesis `hC` of
`M1Production.fixedModularVa3GenericComponentComparison` cannot be supplied, and
that producer is vacuous at the modular production index. -/
theorem fixedGenericShimuraVariety_component_clause_vacuous (hp3 : p ≠ 3)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hpf.out).localRing)) :
    IsIso (ratToGenericBase p hpf.out) ∧
      ∀ C : SchemeConnectedComponent (fixedGenericShimuraVariety p hpf.out T).carrier,
        ¬ geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
          (C.inclusion ≫ (fixedGenericShimuraVariety p hpf.out T).structureMorphism) :=
  ⟨ratToGenericBase_isIso p hpf.out,
    fun C => not_geometricallyConnected_fixedGenericStructureMorphism hp3 T C⟩

end StandardModularLevelThreeGenericScheme
end VasiuICM
