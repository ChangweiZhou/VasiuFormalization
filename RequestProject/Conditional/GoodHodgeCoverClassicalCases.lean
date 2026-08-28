import RequestProject.Conditional.GoodHodgeCoverData

/-!
# Load-bearing classical Dynkin constructions

This file models Vasiu §§6.5–6.6 in a fixed `HodgeCoverTheory`.  Source
representation data contains no final cover group, cover datum, embedding, or
adjoint equivalence.  Those objects are constructed from the exact Dynkin case;
the remaining Deligne, adjoint, reflex, and integral assertions are interfaces
indexed by that constructed candidate.
-/

namespace VasiuICM

universe u

/-- Classical Dynkin types occurring in Vasiu §§6.5–6.6. -/
inductive ClassicalDynkinType
  | A (rank : ℕ) (nontrivialInvolution : Bool)
  | B (rank : ℕ) | C (rank : ℕ) | DR (rank : ℕ) | DH (rank : ℕ)
  deriving DecidableEq

/-- **Common classical cases of Vasiu §6.6.5.1:** `B_l`, `C_l`, `D_l^R`,
`D_l^H`, and `A_l` with trivial involution. -/
def IsCommonClassicalCase : ClassicalDynkinType → Prop
  | .A _ false | .B _ | .C _ | .DR _ | .DH _ => True
  | .A _ true => False

/-- **Exceptional classical case of Vasiu §6.6.5.1:** `A_l` with nontrivial
involution. -/
def IsANontrivialCase : ClassicalDynkinType → Prop
  | .A _ true => True
  | _ => False

/-- The intended classical Dynkin partition is exhaustive. -/
theorem classicalCase_exhaustive (d : ClassicalDynkinType) :
    IsCommonClassicalCase d ∨ IsANontrivialCase d := by
  cases d with
  | A rank involution => cases involution <;> simp [IsCommonClassicalCase, IsANontrivialCase]
  | B rank => simp [IsCommonClassicalCase]
  | C rank => simp [IsCommonClassicalCase]
  | DR rank => simp [IsCommonClassicalCase]
  | DH rank => simp [IsCommonClassicalCase]

/-- The two branches of the intended classical Dynkin partition are disjoint. -/
theorem classicalCase_disjoint (d : ClassicalDynkinType) :
    ¬ (IsCommonClassicalCase d ∧ IsANontrivialCase d) := by
  cases d with
  | A rank involution => cases involution <;> simp [IsCommonClassicalCase, IsANontrivialCase]
  | B rank => simp [IsANontrivialCase]
  | C rank => simp [IsANontrivialCase]
  | DR rank => simp [IsANontrivialCase]
  | DH rank => simp [IsANontrivialCase]

/-- Type-valued selection of the exact classical branch, permitting the branch
to determine constructed data rather than merely proving a proposition. -/
inductive SelectedClassicalCase (d : ClassicalDynkinType) : Type
  | common (h : IsCommonClassicalCase d)
  | aNontrivial (h : IsANontrivialCase d)

/-- The selected branch is computed from the Dynkin type itself. -/
def selectClassicalCase (d : ClassicalDynkinType) : SelectedClassicalCase d := by
  cases d with
  | A rank involution =>
      cases involution with
      | false => exact .common trivial
      | true => exact .aNontrivial trivial
  | B rank => exact .common trivial
  | C rank => exact .common trivial
  | DR rank => exact .common trivial
  | DH rank => exact .common trivial

/-- Auxiliary construction of the commuting product action used in Vasiu
§6.6.5.1. -/
def classicalCase1ProductActionAux
    {Z G H : Type u} [Group Z] [Group G] [Group H]
    (z : Z →* H) (g : G →* H)
    (comm : ∀ a b, z a * g b = g b * z a) : Z × G →* H where
  toFun x := z x.1 * g x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc
      z x.1 * z y.1 * (g x.2 * g y.2) =
        z x.1 * (z y.1 * g x.2) * g y.2 := by simp [mul_assoc]
      _ = z x.1 * (g x.2 * z y.1) * g y.2 := by rw [comm y.1 x.2]
      _ = (z x.1 * g x.2) * (z y.1 * g y.2) := by simp [mul_assoc]

/-- **Source representation data for the common Dynkin branch.**  These are
central and derived source groups and their commuting actions, not a completed
cover or a pre-existing embedding. -/
structure ClassicalCommonRepresentationData
    (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T)
    (H : Type u) [Group H] where
  CentralTorus : Type u
  AuxiliaryDerived : Type u
  centralTorusGroup : Group CentralTorus
  auxiliaryDerivedGroup : Group AuxiliaryDerived
  centralAction : CentralTorus →* H
  derivedAction : AuxiliaryDerived →* H
  actions_commute : ∀ z g, centralAction z * derivedAction g = derivedAction g * centralAction z

attribute [instance] ClassicalCommonRepresentationData.centralTorusGroup
attribute [instance] ClassicalCommonRepresentationData.auxiliaryDerivedGroup

/-- **Corrected §6.6.5.2 PEL source data on the original module.**  The PEL
group is the displayed centralizer subtype and its representation carrier is
definitionally the source carrier `M`; no doubled carrier or self-equivalence
evidence is present. -/
structure ATypePELRefinementData
    (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T)
    (H M : Type u) [Group H] [AddCommGroup M] where
  Endomorphism : Type u
  endomorphisms : Set Endomorphism
  commutesWith : H → Endomorphism → Prop
  PELGroup := {g : H // ∀ e ∈ endomorphisms, commutesWith g e}
  pelGroup : Group PELGroup
  pelToSymplectic : PELGroup →* H
  IsReductiveIntegralGroup : Type u → Prop
  pelGroup_reductive : IsReductiveIntegralGroup PELGroup
  PELCarrier := M

attribute [instance] ATypePELRefinementData.pelGroup

/-- **Source representation data for nontrivial-involution `A_l`.**  The
surjective finite-kernel two-torus map and the PEL centralizer action are actual
maps.  They will be used to prove the constructed candidate's central-extension
field. -/
structure ANontrivialInvolutionRepresentationData
    (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T)
    (H M : Type u) [Group H] [AddCommGroup M] where
  ResKSGm : Type u
  ResFGm : Type u
  TKS : Type u
  resKSGmGroup : Group ResKSGm
  resFGmGroup : Group ResFGm
  tksGroup : Group TKS
  torusIsogeny : ResFGm × TKS →* ResKSGm
  torusIsogeny_spec : T.IsIsogeny torusIsogeny
  resKSGmAction : ResKSGm →* H
  torusIsogeny_surjective : Function.Surjective torusIsogeny
  torusIsogeny_finiteKernel : Set.Finite (↑(MonoidHom.ker torusIsogeny) : Set (ResFGm × TKS))
  pel : ATypePELRefinementData T A H M
  tksToPEL : TKS →* pel.PELGroup
  scalarAction : ResFGm →* H
  scalar_commutes_with_pel : ∀ z g,
    scalarAction z * pel.pelToSymplectic g = pel.pelToSymplectic g * scalarAction z

attribute [instance] ANontrivialInvolutionRepresentationData.resKSGmGroup
attribute [instance] ANontrivialInvolutionRepresentationData.resFGmGroup
attribute [instance] ANontrivialInvolutionRepresentationData.tksGroup

/-- **Source representation layer for Vasiu's simple classical construction.**
It deliberately contains no final cover group, cover datum, symplectic
embedding, or adjoint equivalence. -/
structure ClassicalSourceRepresentationPackage
    (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T) where
  dynkinType : ClassicalDynkinType
  F : Type u
  K : Type u
  SymplecticGroup : Type u
  symplecticGroup : Group SymplecticGroup
  /-- The rational symplectic space `(W, ψ)` of Vasiu §5.8.3 in which the
  constructed cover is realized. -/
  space : SymplecticSpaceContext.{u} A.p A.p_prime
  /-- The abstract group through which the classical constructions act is
  realized inside the actual similitude group `GSp(W, ψ)`. -/
  symplecticRealization : SymplecticGroup →* similitudeGroup space.psi
  /-- The `ℤ_(p)`-lattice `L` of `W`. -/
  lattice : Submodule (IntLocalizedAt A.p A.p_prime) space.W
  /-- `L` really is a `ℤ_(p)`-lattice of `W`. -/
  lattice_isLattice : space.IsLattice lattice
  BaseDatum : T.ShimuraDatum
  ToricDatum : T.ShimuraDatum
  sourceIntegralModel : ∀ (G : Type u) [Group G], T.IntegralModel G A.p
  sourceHyperspecial : ∀ (G : Type u) [Group G], T.HyperspecialLevel G A.p
  commonData : IsCommonClassicalCase dynkinType →
    ClassicalCommonRepresentationData T A SymplecticGroup
  aNontrivialData : IsANontrivialCase dynkinType →
    ANontrivialInvolutionRepresentationData T A SymplecticGroup space.W

attribute [instance] ClassicalSourceRepresentationPackage.symplecticGroup

/-- **Candidate cover constructed in Lean from a selected Dynkin branch.** -/
structure ClassicalConstructedCoverCandidate
    (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A) where
  CoverGroup : Type u
  coverGroup : Group CoverGroup
  CoverDatum : T.ShimuraDatum
  symplecticEmbedding : CoverGroup →* U.SymplecticGroup
  integralModel : T.IntegralModel CoverGroup A.p
  hyperspecialLevel : T.HyperspecialLevel CoverGroup A.p
  constructionCase : IsCommonClassicalCase U.dynkinType ∨ IsANontrivialCase U.dynkinType

attribute [instance] ClassicalConstructedCoverCandidate.coverGroup

/-- **Common-case candidate of §6.6.5.1.**  Its cover group is definitionally
the central/derived product and its embedding is definitionally the commuting
product action. -/
def constructCommonClassicalCandidate
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (h : IsCommonClassicalCase U.dynkinType) :
    ClassicalConstructedCoverCandidate T A U :=
  let E := U.commonData h
  { CoverGroup := E.CentralTorus × E.AuxiliaryDerived
    coverGroup := inferInstance
    CoverDatum := T.DatumProduct U.BaseDatum U.ToricDatum
    symplecticEmbedding := classicalCase1ProductActionAux
      E.centralAction E.derivedAction E.actions_commute
    integralModel := U.sourceIntegralModel _
    hyperspecialLevel := U.sourceHyperspecial _
    constructionCase := Or.inl h }

/-- **Nontrivial `A_l` candidate of §§6.6.5.1–6.6.5.2.**  Its action is
definitionally the scalar action times the action through the actual PEL
centralizer on the original module. -/
def constructANontrivialCandidate
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (h : IsANontrivialCase U.dynkinType) :
    ClassicalConstructedCoverCandidate T A U :=
  let E := U.aNontrivialData h
  { CoverGroup := E.ResFGm × E.TKS
    coverGroup := inferInstance
    CoverDatum := T.DatumProduct U.BaseDatum U.ToricDatum
    symplecticEmbedding := classicalCase1ProductActionAux E.scalarAction
      (E.pel.pelToSymplectic.comp E.tksToPEL)
      (fun z t => E.scalar_commutes_with_pel z (E.tksToPEL t))
    integralModel := U.sourceIntegralModel _
    hyperspecialLevel := U.sourceHyperspecial _
    constructionCase := Or.inr h }

/-- **Exact adjoint/Hodge/reflex theorem for the constructed classical
candidate**, corresponding to the Deligne and reflex-field inputs in §§6.5–6.6. -/
structure ClassicalAdjointHodgeTheorems
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (C : ClassicalConstructedCoverCandidate T A U) where
  hodgeDatum : T.IsHodgeDatum C.CoverGroup C.CoverDatum
  adjointGroupIso : T.AdjointGroup C.CoverGroup ≃* A.Group
  adjointDatum_eq : T.AdjointDatum C.CoverDatum = A.Datum
  /-- **Vasiu §6.5.1.1(c)** for the constructed classical candidate: an equality
  of actual subfields of the fixed algebraic closure of `ℚ`, the right-hand side
  being the field compositum. -/
  reflexFieldCompatibility :
    T.ReflexField C.CoverDatum =
      ReflexNumberField.composite (T.ReflexField A.Datum) (T.ToricReflexField C.CoverDatum)

/-- **The actual map `f : G → GSp(W,ψ)` of the constructed classical
candidate**: the constructed action, realized inside the similitude group. -/
def classicalSymplecticMap
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (C : ClassicalConstructedCoverCandidate T A U) :
    C.CoverGroup →* similitudeGroup U.space.psi :=
  U.symplecticRealization.comp C.symplecticEmbedding

/-- **The Vasiu §5.8.3 context of the constructed classical candidate**: the
symplectic space `(W,ψ)` of the source package, the actual injective map
`f : G ↪ GSp(W,ψ)` it constructs, and the `ℤ_(p)`-lattice `L`. -/
def classicalGoodLatticeContext
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (C : ClassicalConstructedCoverCandidate T A U)
    (hinj : Function.Injective (classicalSymplecticMap T A U C)) :
    GoodLatticeSourceContext A.p A.p_prime C.CoverGroup where
  embedding :=
    { space := U.space
      f := classicalSymplecticMap T A U C
      f_injective := hinj }
  lattice := U.lattice
  lattice_isLattice := U.lattice_isLattice

/-- **Exact representation theorem for the constructed classical candidate**
(Deligne universal isogeny, faithfulness, and Vasiu §5.8.3/§5.8.1 goodness of
the constructed lattice context and embedding).

After the cluster-2 architecture inversion the goodness fields are no longer
about a caller-chosen predicate applied to a bare `Submodule ℤ`: they are about
`T.IsGoodLatticeWithRespectTo` applied to the constructed context, whose
perfectness half is an actual mathematical statement. -/
structure ClassicalRepresentationTheorems
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (C : ClassicalConstructedCoverCandidate T A U) where
  embedding_injective : Function.Injective (classicalSymplecticMap T A U C)
  lattice_good :
    T.IsGoodLatticeWithRespectTo (classicalGoodLatticeContext T A U C embedding_injective)
  embedding_good : T.IsGoodEmbeddingWithRespectTo
    (classicalGoodLatticeContext T A U C embedding_injective).embedding
  AbelianRealization : Type u
  realizationGroup : AbelianRealization → Type u
  realizationGroupInst : ∀ B, Group (realizationGroup B)
  derivedIsogeny : ∀ B, T.DerivedGroup C.CoverGroup →* T.DerivedGroup (realizationGroup B)
  deligne_universal_isogeny : ∀ B, T.IsIsogeny (derivedIsogeny B)

/-- **Exact integral-model theorem for the constructed classical candidate.** -/
structure ClassicalIntegralModelTheorems
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (C : ClassicalConstructedCoverCandidate T A U) where
  integralModel_spec : T.IsIntegralModel A.p C.integralModel
  integralModel_unramified : T.IsUnramified A.p C.integralModel
  hyperspecial_compatible : T.IsLevelCompatible C.hyperspecialLevel A.hyperspecialLevel

/-- **Common-case central-extension theorem.**  It is indexed by the actual
constructed product action. -/
structure CommonCentralExtensionTheorem
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (h : IsCommonClassicalCase U.dynkinType) where
  Target : Type u
  targetGroup : Group Target
  map : (constructCommonClassicalCandidate T A U h).CoverGroup →* Target
  centralExtension : T.IsCentralExtension map

attribute [instance] CommonCentralExtensionTheorem.targetGroup

/-- **The actual nontrivial-`A_l` central map of Vasiu §6.6.5.2.**
It is definitionally the scalar-plus-PEL action constructed for the candidate;
it is not an independently supplied map. -/
def aNontrivialCentralMap
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (h : IsANontrivialCase U.dynkinType) :
    (constructANontrivialCandidate T A U h).CoverGroup →* U.SymplecticGroup :=
  (constructANontrivialCandidate T A U h).symplecticEmbedding

/-- **Two-torus/PEL central-extension theorem for nontrivial `A_l`.**  The
source theorem applies only to `aNontrivialCentralMap`, and its commutative
square identifies that exact scalar-plus-PEL action with the action obtained by
composing the two-torus isogeny with the `ResKSGm` action. -/
structure ANontrivialCentralExtensionTheorem
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (h : IsANontrivialCase U.dynkinType) where
  diagram_commutes :
    aNontrivialCentralMap T A U h =
      (U.aNontrivialData h).resKSGmAction.comp (U.aNontrivialData h).torusIsogeny
  aNontrivialCentralMap_isCentralExtension :
    T.IsIsogeny (U.aNontrivialData h).torusIsogeny →
    Function.Surjective (U.aNontrivialData h).torusIsogeny →
    Set.Finite (↑(MonoidHom.ker (U.aNontrivialData h).torusIsogeny) :
      Set ((U.aNontrivialData h).ResFGm × (U.aNontrivialData h).TKS)) →
    (U.aNontrivialData h).pel.IsReductiveIntegralGroup
      (U.aNontrivialData h).pel.PELGroup →
    aNontrivialCentralMap T A U h =
      (U.aNontrivialData h).resKSGmAction.comp (U.aNontrivialData h).torusIsogeny →
    T.IsCentralExtension (aNontrivialCentralMap T A U h)

/-- Assemble a fixed-semantic good cover from an already constructed candidate
and separately named standard theorem interfaces. -/
def goodHodgeCover_of_constructedCandidate
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (C : ClassicalConstructedCoverCandidate T A U)
    (H : ClassicalAdjointHodgeTheorems T A U C)
    (R : ClassicalRepresentationTheorems T A U C)
    (I : ClassicalIntegralModelTheorems T A U C)
    (Target : Type u) [Group Target] (f : C.CoverGroup →* Target)
    (hf : T.IsCentralExtension f) : GoodHodgeCoverData T A where
  CoverGroup := C.CoverGroup
  coverGroup := C.coverGroup
  CoverDatum := C.CoverDatum
  isHodgeDatum := H.hodgeDatum
  adjointGroupIso := H.adjointGroupIso
  adjointDatum_eq := H.adjointDatum_eq
  AbelianRealization := R.AbelianRealization
  realizationGroup := R.realizationGroup
  realizationGroupInst := R.realizationGroupInst
  derivedIsogeny := R.derivedIsogeny
  derivedIsogeny_spec := R.deligne_universal_isogeny
  reflexFieldCompatibility := H.reflexFieldCompatibility
  IntegralModelAtP := C.integralModel
  integralModel_spec := I.integralModel_spec
  unramifiedAtP := I.integralModel_unramified
  hyperspecialLevel := C.hyperspecialLevel
  hyperspecialCompatibility := I.hyperspecial_compatible
  goodLatticeContext := classicalGoodLatticeContext T A U C R.embedding_injective
  goodLatticeAtP := R.lattice_good
  goodEmbeddingAtP := R.embedding_good
  CentralExtensionTarget := Target
  centralExtensionTargetGroup := inferInstance
  centralExtensionMap := f
  centralExtension_spec := hf

/-- **Simple classical theorem of Vasiu §§6.5–6.6.**  The branch is derived
from `U.dynkinType`.  The common action or nontrivial `A_l` two-torus/PEL action
is definitionally the candidate embedding, and its case-specific theorem proves
an actual field of the final fixed-semantic output. -/
def goodHodgeCover_simpleClassical
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (commonH : ∀ h : IsCommonClassicalCase U.dynkinType,
      ClassicalAdjointHodgeTheorems T A U (constructCommonClassicalCandidate T A U h))
    (commonR : ∀ h : IsCommonClassicalCase U.dynkinType,
      ClassicalRepresentationTheorems T A U (constructCommonClassicalCandidate T A U h))
    (commonI : ∀ h : IsCommonClassicalCase U.dynkinType,
      ClassicalIntegralModelTheorems T A U (constructCommonClassicalCandidate T A U h))
    (commonC : ∀ h : IsCommonClassicalCase U.dynkinType,
      CommonCentralExtensionTheorem T A U h)
    (aH : ∀ h : IsANontrivialCase U.dynkinType,
      ClassicalAdjointHodgeTheorems T A U (constructANontrivialCandidate T A U h))
    (aR : ∀ h : IsANontrivialCase U.dynkinType,
      ClassicalRepresentationTheorems T A U (constructANontrivialCandidate T A U h))
    (aI : ∀ h : IsANontrivialCase U.dynkinType,
      ClassicalIntegralModelTheorems T A U (constructANontrivialCandidate T A U h))
    (aC : ∀ h : IsANontrivialCase U.dynkinType,
      ANontrivialCentralExtensionTheorem T A U h) : GoodHodgeCoverData T A := by
  cases hcase : selectClassicalCase U.dynkinType with
  | common h =>
    exact goodHodgeCover_of_constructedCandidate T A U
      (constructCommonClassicalCandidate T A U h) (commonH h) (commonR h) (commonI h)
      (commonC h).Target (commonC h).map (commonC h).centralExtension
  | aNontrivial h =>
    have hcentral : T.IsCentralExtension (aNontrivialCentralMap T A U h) :=
      (aC h).aNontrivialCentralMap_isCentralExtension
        (U.aNontrivialData h).torusIsogeny_spec
        (U.aNontrivialData h).torusIsogeny_surjective
        (U.aNontrivialData h).torusIsogeny_finiteKernel
        (U.aNontrivialData h).pel.pelGroup_reductive (aC h).diagram_commutes
    exact goodHodgeCover_of_constructedCandidate T A U
      (constructANontrivialCandidate T A U h) (aH h) (aR h) (aI h)
      U.SymplecticGroup (aNontrivialCentralMap T A U h) hcentral

end VasiuICM

#print axioms VasiuICM.classicalCase_exhaustive
#print axioms VasiuICM.classicalCase_disjoint
#print axioms VasiuICM.classicalCase1ProductActionAux
#print axioms VasiuICM.goodHodgeCover_simpleClassical
