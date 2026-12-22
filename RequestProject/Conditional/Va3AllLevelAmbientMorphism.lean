import RequestProject.Conditional.Va3GaloisComponentDescentCore
import RequestProject.Conditional.HealthyCoverGenericMorphismExtension
import RequestProject.Conditional.GenericDominanceUniqueness

/-!
# Va3 component maps through the all-level ambient object

Source: Va3, §3.2.3(1)-(3), §3.3.2, and Lemma 6.2.3. The source file
`Va3_src/Va3_2003.tex` was reread at Git blob
`caea0e1cde70a2cd7615aa00740bce342995d380`.

The actual effective Galois component quotient has a healthy cover supplied
by the existing source component. The new generic-morphism extension theorem
therefore maps it into an all-level ambient object carrying EP. Equivariance
extends integrally there, and maps to finite quotients are then constructed
using their categorical universal properties and exact level containment.
No full-group finite-level action `P.baseGenericAction` or `J.action` is used.

For a translated component, the required source level is constrained by the
conjugate of its image in the ambient acting group. This replaces the legacy
argument that one fixed compact kernel automatically works after every
finite-level ambient translation.

This is a proof from actual generic morphisms, actual all-level actions and
actual quotient data. Constructing the generic all-level Shimura morphisms
and suitable source level systems in the production chain remains separate
mathematical work. Existing source types still retain their legacy fields;
this module does not claim to make the complete production instantiable.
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

/-- Extend the actual generic map into the all-level ambient cover by its
extension property, tested on the healthy finite-Galois source component.
No EP or full-group action at the finite ambient level is used. -/
def descendedToAllLevel :
    {a : Q.descendedComponent.carrier ⟶ X.carrier //
      a ≫ X.structureMorphism = Q.descendedComponent.structureMorphism} := by
  haveI := Q.projection_etale I A K
  haveI := Q.projection_surjective I A K
  exact ICMGeometry.extendGenericMorphismOfHealthyQuotient
    D.targetGenericShimuraVariety.testClass
    Q.descendedComponent.structureMorphism
    (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap)
    X.structureMorphism
    (A.targetHealthyBaseChange.restrict _ (E.sourceComponent_healthy A I.sourceComponent))
    X.extensionProperty
    Q.projection (by
      simpa only [Va3FiniteGaloisBase.sourceComponentStructure, Category.assoc] using!
        Q.projection_over)
    (I.componentAction A) Q.projection_isQuotient u hu

theorem descendedToAllLevel_generic :
    ICMGeometry.genericFibreMap (Q.descendedToAllLevel I A K X u hu).1
      (Q.descendedToAllLevel I A K X u hu).2 = u := by
  haveI := Q.projection_etale I A K
  haveI := Q.projection_surjective I A K
  exact ICMGeometry.extendGenericMorphismOfHealthyQuotient_generic
    D.targetGenericShimuraVariety.testClass
    Q.descendedComponent.structureMorphism
    (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap)
    X.structureMorphism
    (A.targetHealthyBaseChange.restrict _ (E.sourceComponent_healthy A I.sourceComponent))
    X.extensionProperty
    Q.projection (by
      simpa only [Va3FiniteGaloisBase.sourceComponentStructure, Category.assoc] using!
        Q.projection_over)
    (I.componentAction A) Q.projection_isQuotient u hu

/-- If the actual generic lift projects to the prescribed component map,
its integral extension projects to the already constructed ambient map.
The proof uses descended flatness and separatedness of the finite ambient
model, without smoothness of the all-level descended component. -/
theorem descendedToAllLevel_proj_eq_descendedToAmbient
    [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    (hproj : u ≫ ICMGeometry.genericFibreMap X.proj (by rfl) =
      ICMGeometry.genericFibreMap (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K)) :
    (Q.descendedToAllLevel I A K X u hu).1 ≫ X.proj =
      Q.descendedToAmbient I A K := by
  haveI : Flat Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_flat (I.galoisComponentDescentDatum A K)
  have hOver : ((Q.descendedToAllLevel I A K X u hu).1 ≫ X.proj) ≫
      D.baseModelOverTargetPrime.structureMorphism =
        Q.descendedComponent.structureMorphism := by
    rw [Category.assoc]
    exact (Q.descendedToAllLevel I A K X u hu).2
  apply GenericDominance.hom_ext_over_base_of_flat hOver (Q.descendedToAmbient_over I A K)
  rw [ICMGeometry.genericFibreMap_comp
    (Q.descendedToAllLevel I A K X u hu).1 (Q.descendedToAllLevel I A K X u hu).2
    X.proj (by rfl), Q.descendedToAllLevel_generic I A K X u hu]
  exact hproj

/-- The all-level extension intertwines the actual stabilizer action with
an actual ambient action whenever their generic morphism is equivariant. -/
theorem descendedToAllLevel_equivariant
    (H : Va3TargetComponentStabilizerData D E C)
    {Gamma : Type v} [Group Gamma]
    (rho : FiniteLevel.HeckeAction Gamma X.structureMorphism)
    (phi : H.stabilizer →* Gamma)
    (u_equivariant : ∀ g : H.stabilizer,
      (Q.descendedGenericStabilizerAction I A K H g).toHom ≫ u =
        u ≫ ICMGeometry.genericFibreMap (rho (phi g)).toHom
          (FiniteLevel.AutOver.toHom_over (rho (phi g))))
    (g : H.stabilizer) :
    (Q.descendedStabilizerAction I A K H g).toHom ≫
        (Q.descendedToAllLevel I A K X u hu).1 =
      (Q.descendedToAllLevel I A K X u hu).1 ≫ (rho (phi g)).toHom := by
  haveI := Q.projection_etale I A K
  haveI := Q.projection_surjective I A K
  exact ICMGeometry.extendGenericMorphismOfHealthyQuotient_equivariant
    D.targetGenericShimuraVariety.testClass
    Q.descendedComponent.structureMorphism
    (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap)
    X.structureMorphism
    (A.targetHealthyBaseChange.restrict _ (E.sourceComponent_healthy A I.sourceComponent))
    X.extensionProperty
    Q.projection (by
      simpa only [Va3FiniteGaloisBase.sourceComponentStructure, Category.assoc] using!
        Q.projection_over)
    (I.componentAction A) Q.projection_isQuotient u hu
    (Q.descendedStabilizerAction I A K H) (rho.comp phi)
    (by
      intro gamma
      rw [Q.descendedStabilizerAction_generic I A K H gamma]
      exact u_equivariant gamma) g

/-- The compact quotient maps to the finite ambient model by first mapping
to the all-level ambient object and only then quotienting. Compatibility of
the actual level subgroups replaces a full-group action on the finite model. -/
def compactQuotientToAmbientViaAllLevel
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
    (hlevel : ∀ k ∈ H.compactOpen.toSubgroup, phi k ∈ L) :
    R.quotient.Q ⟶ D.baseModelOverTargetPrime.carrier :=
  R.quotient.isQuotient.desc
    ((Q.descendedToAllLevel I A K X u hu).1 ≫ X.proj)
    (by
      intro k hk
      rw [← Category.assoc,
        Q.descendedToAllLevel_equivariant I A K X u hu H rho phi u_equivariant k,
        Category.assoc, qX.invariant _ (hlevel k hk)])

@[reassoc (attr := simp)]
theorem projection_compactQuotientToAmbientViaAllLevel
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
    (hlevel : ∀ k ∈ H.compactOpen.toSubgroup, phi k ∈ L) :
    R.quotient.proj ≫ Q.compactQuotientToAmbientViaAllLevel I A K X u hu
      H R rho phi u_equivariant L qX hlevel =
        (Q.descendedToAllLevel I A K X u hu).1 ≫ X.proj :=
  R.quotient.isQuotient.proj_desc _ _

/-- Translate in the all-level ambient scheme before taking its finite
quotient. The exact conjugate-level containment is required; one fixed
compact subgroup is not asserted to work for every translating element. -/
def translatedCompactQuotientToAmbientViaAllLevel
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    {Gamma : Type v} [Group Gamma]
    (rho : FiniteLevel.HeckeAction Gamma X.structureMorphism)
    (phi : H.stabilizer →* Gamma)
    (u_equivariant : ∀ k : H.stabilizer,
      (Q.descendedGenericStabilizerAction I A K H k).toHom ≫ u =
        u ≫ ICMGeometry.genericFibreMap (rho (phi k)).toHom
          (FiniteLevel.AutOver.toHom_over (rho (phi k))))
    (L : Subgroup Gamma) (qX : FiniteLevel.IsFiniteLevelQuotient rho L X.proj)
    (g : Gamma)
    (hlevel : ∀ k ∈ H.compactOpen.toSubgroup, g * phi k * g⁻¹ ∈ L) :
    R.quotient.Q ⟶ D.baseModelOverTargetPrime.carrier :=
  R.quotient.isQuotient.desc
    ((Q.descendedToAllLevel I A K X u hu).1 ≫ (rho g).toHom ≫ X.proj)
    (by
      intro k hk
      rw [← Category.assoc (Q.descendedStabilizerAction I A K H k).toHom,
        Q.descendedToAllLevel_equivariant I A K X u hu H rho phi u_equivariant k,
        Category.assoc]
      exact congrArg (fun z => (Q.descendedToAllLevel I A K X u hu).1 ≫ z)
        (qX.heckeTranslate_invariant (K := L.comap (MulAut.conj g).toMonoidHom) g
          (fun k hk => hk) (phi k) (hlevel k hk)))

@[reassoc (attr := simp)]
theorem projection_translatedCompactQuotientToAmbientViaAllLevel
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    {Gamma : Type v} [Group Gamma]
    (rho : FiniteLevel.HeckeAction Gamma X.structureMorphism)
    (phi : H.stabilizer →* Gamma)
    (u_equivariant : ∀ k : H.stabilizer,
      (Q.descendedGenericStabilizerAction I A K H k).toHom ≫ u =
        u ≫ ICMGeometry.genericFibreMap (rho (phi k)).toHom
          (FiniteLevel.AutOver.toHom_over (rho (phi k))))
    (L : Subgroup Gamma) (qX : FiniteLevel.IsFiniteLevelQuotient rho L X.proj)
    (g : Gamma)
    (hlevel : ∀ k ∈ H.compactOpen.toSubgroup, g * phi k * g⁻¹ ∈ L) :
    R.quotient.proj ≫ Q.translatedCompactQuotientToAmbientViaAllLevel I A K X u hu
      H R rho phi u_equivariant L qX g hlevel =
        (Q.descendedToAllLevel I A K X u hu).1 ≫ (rho g).toHom ≫ X.proj :=
  R.quotient.isQuotient.proj_desc _ _

end Va3EffectiveGaloisComponentDescent
end VasiuICM
#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.descendedToAllLevel
#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.descendedToAllLevel_proj_eq_descendedToAmbient

#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.compactQuotientToAmbientViaAllLevel

#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.translatedCompactQuotientToAmbientViaAllLevel
