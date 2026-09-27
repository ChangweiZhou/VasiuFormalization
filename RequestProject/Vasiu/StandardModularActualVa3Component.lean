import RequestProject.Vasiu.StandardModularActualGenericBoundary
import RequestProject.Vasiu.StandardModularHeckeVa3Component

/-!
# Va3 6.2.3's component step at the boundary carrying the actual generic objects

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712 (the component step) and line
  664 (`K₀ = W(𝔽)[1/p]`).
* `Va3_src/Va3_2003.tex`, §3.2.7 (2), (3): the adjoint replacement and the
  toric-part replacement — the two morphisms of generic Shimura varieties which
  the boundary of `StandardModularActualGenericBoundary` carries as actual, and
  in the adjoint case non-invertible, morphisms.

`StandardModularVa3GenericBoundaryComponent` constructs Va3 6.2.3's fields `C`,
`I` and `SFF` for every boundary carrying a `ModularGenericPresentation`.  That
presentation is now *index-aware*: each datum index carries its own generic
object over `Spec ℚ`.  This module shows that the boundary
`StandardModularActualGenericBoundary.actualModularBoundary`, which attaches the
three **actual** generic Shimura schemes (Hodge cover, adjoint quotient
`Spec R^σ`, toric-target class-set object) to the three data, carries such a
presentation as soon as each of the three objects is connected and satisfies
Va3's `K₀` clause — exactly the two properties of a generic Shimura variety that
the source uses.

* `actualBoundaryPresentation` — the presentation, from three
  `StandardModularHeckeVa3Component.GenericObjectPresentation`s.
* `actualModularBoundary_functoriality_hom_isIso` — Deligne functoriality at the
  actual boundary is an isomorphism exactly when the underlying comparison
  morphism of the package is; this replaces the blanket invertibility which the
  actual adjoint quotient refutes.
* `actual_va3ComponentComparison`, `actual_sourceIntegralComponent`,
  `actual_sourceIntegralComponent_faithfullyFlat` — Va3 6.2.3's fields `C`, `I`
  and `SFF` for a modular transfer datum over the actual boundary.
* `toricToCover_functoriality_hom_isIso` — at the toric-target-to-Hodge-cover
  index the required invertibility is a theorem, by the class-set computation
  `ℚ^× \ 𝔸_f^× / H^{tor} = {1}` carried by the package; so the hypothesis of the
  three results above is discharged for a transfer datum sitting at those two
  indices.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularActualVa3Component

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularFixedGenericK0Components
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open StandardModularVa3GenericBoundaryComponent StandardModularHeckeVa3Component

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

/-! ## 1. The three actual objects as a datum-indexed family -/

variable (P : ModularGenericPackage p hp)
    (Qc : GenericObjectPresentation p hp P.coverObject)
    (Qa : GenericObjectPresentation p hp P.adjointObject)
    (Qt : GenericObjectPresentation p hp P.targetObject)

/-- The scheme over `Spec ℚ` attached to each modular datum by three
presentations of the actual generic objects. -/
def actualW : boundary.Datum → Scheme.{0}
  | .cover => Qc.W
  | .adjoint => Qa.W
  | .target => Qt.W

/-- Its structure morphism over `Spec ℚ`. -/
def actualWq : (X : boundary.Datum) → actualW P Qc Qa Qt X ⟶ Spec (CommRingCat.of ℚ)
  | .cover => Qc.wq
  | .adjoint => Qa.wq
  | .target => Qt.wq

/-- **The boundary carrying the three actual generic objects carries a Va3 6.2.3
component presentation.**

Its datum-indexed generic objects are the Hodge cover, the actual adjoint
quotient and the toric-target object; connectedness and the `K₀` clause are the
corresponding properties of those three schemes.  No index-blindness is used:
the three objects are genuinely different, and the presentation no longer
demands that Deligne functoriality be invertible. -/
def actualBoundaryPresentation :
    ModularGenericPresentation p hp (actualModularBoundary P) where
  W := actualW P Qc Qa Qt
  wq := actualWq P Qc Qa Qt
  connectedW X := by
    cases X
    · exact Qc.connectedW
    · exact Qa.connectedW
    · exact Qt.connectedW
  k0 X _ := by
    cases X
    · exact fun incl h pt hr => Qc.k0 incl h pt hr
    · exact fun incl h pt hr => Qa.k0 incl h pt hr
    · exact fun incl h pt hr => Qt.k0 incl h pt hr
  exists_iso := by
    intro G H X v hv
    subst hv
    cases X
    · rw [actualModularBoundary_cover P G H]
      exact ⟨Qc.iso, genericBaseRatIso p hp, Qc.isoOver⟩
    · rw [actualModularBoundary_adjoint P G H]
      exact ⟨Qa.iso, genericBaseRatIso p hp, Qa.isoOver⟩
    · rw [actualModularBoundary_target P G H]
      exact ⟨Qt.iso, genericBaseRatIso p hp, Qt.isoOver⟩

/-! ## 2. When Deligne functoriality at the actual boundary is invertible -/

omit [Fact p.Prime] in
/-- **Deligne functoriality at the actual boundary is an isomorphism precisely
when the package's own comparison morphism is.**

At the index-blind boundary every functoriality morphism was invertible; here
invertibility has to be earned by the actual morphism of the package in the
relevant direction.  It is available for the toric-target-to-cover comparison
and refuted for the cover-to-adjoint one. -/
theorem actualModularBoundary_functoriality_hom_isIso
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : boundary.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂)
    (hv : v₁ = basePrime p hp)
    (hmap : ∀ h : DatumMapAllowed X₁ X₂, IsIso ((packageFamily P).map X₁ X₂ h)) :
    IsIso ((actualModularBoundary P).finiteMapFunctoriality f).hom := by
  subst hv
  refine isIso_familyBaseChangeMap_hom (fun u => familyAt P _ u) X₂ X₁
    (allowed_of_mapsDatum _ f.tripleMap.pairMap.mapsDatum)
    f.targetReflexField_le_source f.sourcePrime_liesOver_target ?_
  have key : ∀ (F : GSVMapFamily (boundary.reflexField (.adjoint)) (basePrime p hp)),
      F = packageFamily P → ∀ h, IsIso (F.map X₁ X₂ h) := by
    rintro F rfl h
    exact hmap h
  exact key _ (familyAt_base P) _

omit [Fact p.Prime] in
/-- **At the toric-target-to-Hodge-cover index the invertibility Va3 6.2.3 needs
is a theorem.**  It is the package field `targetToCover_isIso`, i.e. the
class-set computation `ℚ^× \ 𝔸_f^× / H^{tor} = {1}` at the exact production
level. -/
theorem toricToCover_functoriality_hom_isIso
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.cover) H₁ H₂ v₁ v₂)
    (hv : v₁ = basePrime p hp) :
    IsIso ((actualModularBoundary P).finiteMapFunctoriality f).hom :=
  actualModularBoundary_functoriality_hom_isIso P f hv fun _ => P.targetToCover_isIso

/-! ## 3. Va3 6.2.3's fields `C`, `I` and `SFF` over the actual boundary -/

variable {Lb : GoodEmbeddingBoundary}
    (D : CorrectedPreabelianTransferData p hp boundary Lb (actualModularBoundary P))
    [IsIso D.coverAllLevel.proj]

/-- **Va3 Lemma 6.2.3's field `C` at the boundary carrying the actual generic
objects.**

The chosen component of the target generic Shimura variety is the whole scheme,
the matching Hodge-cover component and the comparison isomorphism are
constructed, the comparison base is Va3's own `K₀ = Frac(W(𝔽̄_p))`, and the
`K₀`-level clause is the one carried by the presentation of the actual objects.
The only extra hypothesis is that the package's comparison morphism between the
two data of the transfer datum is invertible — for the toric-target and
Hodge-cover indices this is `toricToCover_functoriality_hom_isIso`. -/
def actual_va3ComponentComparison (hbase : D.basePrime = basePrime p hp)
    (hcoverDatum : D.hodgeCover.coverDatum ≠ .adjoint)
    (hfunct : IsIso D.targetToCoverGenericFunctoriality.hom) :
    Va3GenericComponentComparison D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) :=
  va3ComponentComparison (actualBoundaryPresentation P Qc Qa Qt) D hbase hcoverDatum hfunct

/-- **Va3 Lemma 6.2.3's field `I` at the boundary carrying the actual generic
objects**: the integral component `C''_p` of the auxiliary integral canonical
model, with both generic-fibre identifications. -/
def actual_sourceIntegralComponent (hbase : D.basePrime = basePrime p hp)
    [ConnectedSpace D.coverModel.carrier]
    (C : Va3GenericComponentComparison D (trivialGaloisBase D.targetPrime.localRing)) :
    Va3SourceIntegralComponent D (trivialGaloisBase D.targetPrime.localRing) C :=
  sourceIntegralComponent (actualBoundaryPresentation P Qc Qa Qt) D hbase C

/-- **Va3 Lemma 6.2.3's field `SFF` at the boundary carrying the actual generic
objects**: the selected integral component is faithfully flat over the
reflex-prime discrete valuation ring. -/
theorem actual_sourceIntegralComponent_faithfullyFlat
    (hbase : D.basePrime = basePrime p hp)
    [ConnectedSpace D.coverModel.carrier]
    (hsurj : Surjective D.coverModel.structureMorphism)
    (C : Va3GenericComponentComparison D (trivialGaloisBase D.targetPrime.localRing)) :
    Va3EffectiveGaloisComponentDescent.Va3SelectedSourceComponentFaithfulFlatness
      (actual_sourceIntegralComponent P Qc Qa Qt D hbase C) :=
  sourceIntegralComponent_faithfullyFlat (actualBoundaryPresentation P Qc Qa Qt) D hbase hsurj C

end StandardModularActualVa3Component
end VasiuICM
