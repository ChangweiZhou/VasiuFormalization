import RequestProject.Conditional.Va3ComponentNormalization
import RequestProject.Conditional.GenericDominanceUniqueness

/-!
# Compact-kernel invariance without all-level smoothness

The compact kernel must preserve the map from the all-level descended
component to the separated finite-level ambient model. Its action is already
constructed using the legitimate all-level extension property.

The descended component is flat by faithfully flat Galois descent, without
using its legacy smoothness field. Over a domain, its generic fibre is
schematically dense. Separatedness then gives uniqueness of the ambient map
without reducedness, smoothness, or finite presentation of the component.

`compactQuotientToAmbientOfIsSeparated` uses this proof directly. It is the
same categorical quotient map as the existing compatibility route. This
removes one use of the wrong-level smoothness hypothesis; it does not remove
the remaining finite-type and normalization consumers elsewhere in the chain.
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace Va3AmbientIntegralData

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}
  {H : Va3TargetComponentStabilizerData D E C}

/-- Uniqueness into a separated finite-level model. Smoothness here is only
needed to supply the old ambient interface's test condition; the proof uses
flatness alone and does not require reducedness or a DVR. -/
theorem hom_ext_of_isSeparated [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    ⦃Y : Scheme.{0}⦄ ⦃fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing⦄
    (hY : Smooth fY) ⦃v w : Y ⟶ D.baseModelOverTargetPrime.carrier⦄
    (hv : v ≫ D.baseModelOverTargetPrime.structureMorphism = fY)
    (hw : w ≫ D.baseModelOverTargetPrime.structureMorphism = fY)
    (h : ICMGeometry.genericFibreMap v hv = ICMGeometry.genericFibreMap w hw) : v = w := by
  haveI := hY
  exact GenericDominance.hom_ext_over_base_of_flat hv hw h

/-- **The ambient integral data from an integral action, for a separated finite-level
model.**  Only the action is an input; uniqueness is `hom_ext_of_isSeparated`. -/
def ofIsSeparated [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    {P : Va3FiniteAdelicMapCompatibility D E C H}
    (action : FiniteLevel.HeckeAction P.baseAmbientGroup
      D.baseModelOverTargetPrime.structureMorphism)
    (action_generic : ∀ gamma : P.baseAmbientGroup,
      ICMGeometry.genericFibreMap (action gamma).toHom
          (FiniteLevel.AutOver.toHom_over (action gamma)) =
        (P.baseGenericAction gamma).toHom) :
    Va3AmbientIntegralData P where
  action := action
  action_generic := action_generic
  hom_ext := hom_ext_of_isSeparated

end Va3AmbientIntegralData

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- Compact-kernel invariance from separatedness and the proved flatness of
the all-level component. Neither its legacy smoothness field nor any
finite-level extension property enters this proof. -/
theorem descendedToAmbient_compact_invariant_of_isSeparated
    [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (gamma : H.compactOpen.toSubgroup) :
    (Q.descendedStabilizerAction I A K H gamma.1).toHom ≫
        Q.descendedToAmbient I A K =
      Q.descendedToAmbient I A K := by
  haveI : Flat Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_flat (I.galoisComponentDescentDatum A K)
  have haOver : ((Q.descendedStabilizerAction I A K H gamma.1).toHom ≫
        Q.descendedToAmbient I A K) ≫
      D.baseModelOverTargetPrime.structureMorphism =
      Q.descendedComponent.structureMorphism := by
    rw [Category.assoc, Q.descendedToAmbient_over I A K]
    exact FiniteLevel.AutOver.toHom_over
      (Q.descendedStabilizerAction I A K H gamma.1)
  apply GenericDominance.hom_ext_over_base_of_flat haOver (Q.descendedToAmbient_over I A K)
  apply ICMGeometry.genericFibre_hom_ext
  · simp only [ICMGeometry.genericFibreMap_proj]
    exact Q.genericFibreProj_descendedCompactAction_toAmbient I A K H P gamma
  · simp only [ICMGeometry.genericFibreMap_struct]

/-- **The compact-quotient-to-ambient map, built without any extension property.**  The
quotient universal property only needs the kernel invariance, supplied here by separatedness. -/
noncomputable def compactQuotientToAmbientOfIsSeparated
    [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H) :
    R.quotient.Q ⟶ D.baseModelOverTargetPrime.carrier :=
  R.quotient.isQuotient.desc (Q.descendedToAmbient I A K) (fun gamma hgamma =>
    Q.descendedToAmbient_compact_invariant_of_isSeparated I A K H P ⟨gamma, hgamma⟩)

/-- It is the existing `compactQuotientToAmbient`, so every consumer of that map can use the
separatedness route. -/
theorem compactQuotientToAmbientOfIsSeparated_eq
    [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (J : Va3AmbientIntegralData P) :
    Q.compactQuotientToAmbientOfIsSeparated I A K H R P =
      Q.compactQuotientToAmbient I A K H R P J := rfl

end Va3EffectiveGaloisComponentDescent

end VasiuICM

#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.descendedToAmbient_compact_invariant_of_isSeparated
#print axioms VasiuICM.Va3AmbientIntegralData.hom_ext_of_isSeparated
#print axioms VasiuICM.SchematicDominance.hom_ext_of_isSeparated
#print axioms VasiuICM.GenericDominance.hom_ext_over_base_of_flat
