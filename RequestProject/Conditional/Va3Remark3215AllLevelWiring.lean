import RequestProject.Conditional.Va3AllLevelAmbientMorphism
import RequestProject.Conditional.Va3Remark3215FiniteLevel

/-!
# Va3 3.2.15 for the compact quotient of a component, through the all-level ambient object

Source: Va3, Remark 3.2.15 and Lemma 6.2.3 (`Va2.tex` l. 2012–2016, 4705–4714).

`compactQuotientToAmbientViaAllLevel_isOpenImmersion_isClosedImmersion`: the map from the compact
quotient `C_p/ℋ₀` of the descended component to the finite ambient quotient `X/L` is an open and
closed immersion, when the all-level map `C_p → X` is open and closed on generic fibres, both
all-level objects lie in the test class (Va3 3.2.2 4) A)), and `L` is the image of `ℋ₀`. This
replaces the legacy derivation from an integral-canonical-model witness for the compact quotient,
whose extension property Va3 does not provide.
-/

noncomputable section
namespace VasiuICM
open AlgebraicGeometry CategoryTheory
universe v
variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}
namespace Va3EffectiveGaloisComponentDescent
variable (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
  (K : I.BaseChangeCompatibility)
  (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K))
  (X : ICMGeometry.AllLevelCoverWithEP D.targetGenericShimuraVariety.testClass
    D.baseModelOverTargetPrime.structureMorphism)
  (u : ICMGeometry.genericFibre Q.descendedComponent.structureMorphism ⟶
    ICMGeometry.genericFibre X.structureMorphism)
  (hu : u ≫ ICMGeometry.genericFibreStruct X.structureMorphism =
    ICMGeometry.genericFibreStruct Q.descendedComponent.structureMorphism)

theorem compactQuotientToAmbientViaAllLevel_isOpenImmersion_isClosedImmersion
    [IsOpenImmersion u] [IsClosedImmersion u]
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        DenseRange (ICMGeometry.genericFibreProj fY).base)
    (haH : D.targetGenericShimuraVariety.testClass.IsHealthyRegular X.structureMorphism)
    (hcH : D.targetGenericShimuraVariety.testClass.IsHealthyRegular
      Q.descendedComponent.structureMorphism)
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    {Gamma : Type v} [Group Gamma]
    (rho : FiniteLevel.HeckeAction Gamma X.structureMorphism)
    (phi : H.stabilizer →* Gamma)
    (u_equivariant : ∀ g : H.stabilizer,
      (Q.descendedGenericStabilizerAction I A K H g).toHom ≫ u =
        u ≫ ICMGeometry.genericFibreMap (rho (phi g)).toHom
          (FiniteLevel.AutOver.toHom_over (rho (phi g))))
    (L : Subgroup Gamma) (qX : FiniteLevel.IsFiniteLevelQuotient rho L X.proj)
    (hlevel : ∀ k ∈ H.compactOpen.toSubgroup, phi k ∈ L)
    (hL : ∀ δ ∈ L, ∃ k ∈ H.compactOpen.toSubgroup, phi k = δ) :
    IsOpenImmersion (Q.compactQuotientToAmbientViaAllLevel I A K X u hu
        H R rho phi u_equivariant L qX hlevel) ∧
      IsClosedImmersion (Q.compactQuotientToAmbientViaAllLevel I A K X u hu
        H R rho phi u_equivariant L qX hlevel) := by
  have hgen := Q.descendedToAllLevel_generic I A K X u hu
  haveI : IsOpenImmersion (ICMGeometry.genericFibreMap (Q.descendedToAllLevel I A K X u hu).1
      (Q.descendedToAllLevel I A K X u hu).2) := by rw [hgen]; infer_instance
  haveI : IsClosedImmersion (ICMGeometry.genericFibreMap (Q.descendedToAllLevel I A K X u hu).1
      (Q.descendedToAllLevel I A K X u hu).2) := by rw [hgen]; infer_instance
  exact ICMGeometry.Remark3215.finiteLevel_isOpenImmersion_isClosedImmersion
    (Q.descendedToAllLevel I A K X u hu).1 (Q.descendedToAllLevel I A K X u hu).2
    N haH genericDense hcH (I.descendedComponent_extensionProperty A K Q) X.extensionProperty
    (Q.descendedStabilizerAction I A K H) rho
    (fun g _ => Q.descendedToAllLevel_equivariant I A K X u hu H rho phi u_equivariant g)
    hL R.quotient.isQuotient qX _
    (Q.projection_compactQuotientToAmbientViaAllLevel I A K X u hu H R rho phi u_equivariant
      L qX hlevel)

end Va3EffectiveGaloisComponentDescent
end VasiuICM

#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.compactQuotientToAmbientViaAllLevel_isOpenImmersion_isClosedImmersion
