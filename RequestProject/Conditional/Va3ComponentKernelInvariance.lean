import RequestProject.Conditional.Va3ComponentNormalization
import RequestProject.Conditional.SmoothTestClassFlatReduced

/-!
# Compact-kernel invariance without a finite-level extension property

Iteration 2, track A (see `docs/ITERATION_02_LOG.md`).

`Va3EffectiveGaloisComponentDescent.descendedToAmbient_compact_invariant` proves that the
compact kernel `𝒽₀` does not move the map from the descended component `C_p` to the ambient
model `M_{O_(v₂)}`.  It uses the ambient model's extension property only for **uniqueness**, and
that extension property is the finite-level one, false for real data.

Here the same conclusion is proved from uniqueness by separatedness
(`GenericDominance.hom_ext_over_base`): `C_p` is smooth over the DVR `O_(v₂)`, hence reduced
and flat with dense generic fibre, and two morphisms into a **separated** model that agree on
generic fibres agree.  The hypotheses are true for real data: the target reflex local ring is a
DVR at a nonzero prime, and finite-level quotients of an integral canonical model are separated
([Va3, 3.2.3.1 2)]).  Neither `hrestrict` nor any extension property appears.

Since iteration 4 the chain's uniqueness input is the field `Va3AmbientIntegralData.hom_ext`;
`Va3AmbientIntegralData.hom_ext_of_isSeparated` supplies it from separatedness, and
`Va3AmbientIntegralData.ofIsSeparated` builds the whole ambient input from an integral action.

The stabilizer action on `C_p` itself (`descendedStabilizerAction`) is built through the
extension property of `C_p`, which since iteration 4 is the legitimate all-level one (the
source model is the base change of the all-level cover `𝓜₁`).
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

/-- **Uniqueness into the finite-level model from separatedness** (true for real data): a
smooth scheme over the discrete valuation ring `O_(v₂)` is reduced with dense generic fibre, and
two morphisms into a separated model that agree on generic fibres agree
(`GenericDominance.hom_ext_over_base`).  No extension property is used. -/
theorem hom_ext_of_isSeparated [IsDiscreteValuationRing D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    ⦃Y : Scheme.{0}⦄ ⦃fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing⦄
    (hY : Smooth fY) ⦃v w : Y ⟶ D.baseModelOverTargetPrime.carrier⦄
    (hv : v ≫ D.baseModelOverTargetPrime.structureMorphism = fY)
    (hw : w ≫ D.baseModelOverTargetPrime.structureMorphism = fY)
    (h : ICMGeometry.genericFibreMap v hv = ICMGeometry.genericFibreMap w hw) : v = w := by
  haveI := hY
  haveI : IsReduced Y := isReduced_of_smooth_over_dvr fY
  exact GenericDominance.hom_ext_over_base hv hw h

/-- **The ambient integral data from an integral action, for a separated finite-level
model.**  Only the action is an input; uniqueness is `hom_ext_of_isSeparated`. -/
def ofIsSeparated [IsDiscreteValuationRing D.targetPrime.localRing]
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

/-- **Compact-kernel invariance of the map to the ambient model, by separatedness.**  Same
conclusion as `descendedToAmbient_compact_invariant`, with the ambient model's (finite-level)
extension property replaced by its separatedness over the target reflex ring. -/
theorem descendedToAmbient_compact_invariant_of_isSeparated
    [IsDiscreteValuationRing D.targetPrime.localRing]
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
  haveI hsm : Smooth Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K)
  haveI : IsReduced Q.descendedComponent.carrier :=
    isReduced_of_smooth_over_dvr Q.descendedComponent.structureMorphism
  haveI : IsDominant (ICMGeometry.genericFibreProj Q.descendedComponent.structureMorphism) :=
    inferInstance
  have haOver : ((Q.descendedStabilizerAction I A K H gamma.1).toHom ≫
        Q.descendedToAmbient I A K) ≫
      D.baseModelOverTargetPrime.structureMorphism =
      Q.descendedComponent.structureMorphism := by
    rw [Category.assoc, Q.descendedToAmbient_over I A K]
    exact FiniteLevel.AutOver.toHom_over
      (Q.descendedStabilizerAction I A K H gamma.1)
  apply GenericDominance.hom_ext_over_base haOver (Q.descendedToAmbient_over I A K)
  apply ICMGeometry.genericFibre_hom_ext
  · simp only [ICMGeometry.genericFibreMap_proj]
    exact Q.genericFibreProj_descendedCompactAction_toAmbient I A K H P gamma
  · simp only [ICMGeometry.genericFibreMap_struct]

/-- **The compact-quotient-to-ambient map, built without any extension property.**  The
quotient universal property only needs the kernel invariance, supplied here by separatedness. -/
noncomputable def compactQuotientToAmbientOfIsSeparated
    [IsDiscreteValuationRing D.targetPrime.localRing]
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
    [IsDiscreteValuationRing D.targetPrime.localRing]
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
