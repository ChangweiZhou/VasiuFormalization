import RequestProject.Conditional.CorrectedPreabelianTransferSourceData

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
  TopologicalSpace

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace ICMGeometry

/-- The canonical identification of a scheme with the pullback of a morphism
along the identity of its target. -/
noncomputable def pullbackIdLeftIso {X Y : Scheme.{0}} (f : X ⟶ Y) :
    X ≅ Limits.pullback (𝟙 Y) f where
  hom := Limits.pullback.lift f (𝟙 X) (by simp)
  inv := Limits.pullback.snd (𝟙 Y) f
  hom_inv_id := by simp
  inv_hom_id := by
    apply Limits.pullback.hom_ext
    · simpa using (Limits.pullback.condition :
        Limits.pullback.fst (𝟙 Y) f ≫ 𝟙 Y =
          Limits.pullback.snd (𝟙 Y) f ≫ f).symm
    · simp

@[reassoc (attr := simp)]
theorem pullbackIdLeftIso_hom_fst {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (pullbackIdLeftIso f).hom ≫ Limits.pullback.fst (𝟙 Y) f = f := by
  simp [pullbackIdLeftIso]

@[reassoc (attr := simp)]
theorem pullbackIdLeftIso_hom_snd {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (pullbackIdLeftIso f).hom ≫ Limits.pullback.snd (𝟙 Y) f = 𝟙 X := by
  simp [pullbackIdLeftIso]

@[reassoc (attr := simp)]
theorem sigmaPullbackComponentIso_hom_fst {iota : Type}
    {S₀ T₀ : Scheme.{0}} (X₀ : iota → Scheme.{0})
    (f₀ : ∀ i, X₀ i ⟶ S₀) (g₀ : T₀ ⟶ S₀) (i : iota) :
    (sigmaPullbackComponentIso X₀ f₀ g₀ i).hom ≫
        Limits.pullback.fst
          (Limits.Sigma.ι X₀ i ≫ Limits.Sigma.desc f₀) g₀ =
      Limits.pullback.fst (f₀ i) g₀ := by
  simp [sigmaPullbackComponentIso]

@[reassoc (attr := simp)]
theorem sigmaPullbackCoverMap_fst {iota : Type} {S₀ T₀ : Scheme.{0}}
    (X₀ : iota → Scheme.{0}) (f₀ : ∀ i, X₀ i ⟶ S₀)
    (g₀ : T₀ ⟶ S₀) (i : iota) :
    (sigmaPullbackCover X₀ f₀ g₀).f i ≫
        Limits.pullback.fst (Limits.Sigma.desc f₀) g₀ =
      Limits.pullback.fst
          (Limits.Sigma.ι X₀ i ≫ Limits.Sigma.desc f₀) g₀ ≫
        Limits.Sigma.ι X₀ i := by
  simp [sigmaPullbackCover]

/-- The arbitrary-coproduct/base-change isomorphism also respects the
projection to the coproduct source. -/
@[reassoc (attr := simp)]
theorem sigmaPullbackIso_hom_fst {iota : Type} {S₀ T₀ : Scheme.{0}}
    (X₀ : iota → Scheme.{0}) (f₀ : ∀ i, X₀ i ⟶ S₀)
    (g₀ : T₀ ⟶ S₀) :
    (sigmaPullbackIso X₀ f₀ g₀).hom ≫
        Limits.pullback.fst (Limits.Sigma.desc f₀) g₀ =
      Limits.Sigma.desc (fun i =>
        Limits.pullback.fst (f₀ i) g₀ ≫ Limits.Sigma.ι X₀ i) := by
  apply Limits.Sigma.hom_ext
  intro i
  simp [sigmaPullbackIso, sigmaPullbackCoverDesc, sigmaPullbackCover]
  change (sigmaPullbackComponentIso X₀ f₀ g₀ i).hom ≫
      Limits.Sigma.ι (fun i => (sigmaPullbackCover X₀ f₀ g₀).X i) i ≫
        sigmaPullbackCoverDesc X₀ f₀ g₀ ≫
          Limits.pullback.fst (Limits.Sigma.desc f₀) g₀ =
    Limits.pullback.fst (f₀ i) g₀ ≫ Limits.Sigma.ι X₀ i
  rw [sigma_ι_sigmaPullbackCoverDesc_assoc, sigmaPullbackCoverMap_fst]
  rw [← Category.assoc, sigmaPullbackComponentIso_hom_fst]

@[reassoc (attr := simp)]
theorem sigmaPullbackIso_inv_desc_fst {iota : Type}
    {S₀ T₀ : Scheme.{0}} (X₀ : iota → Scheme.{0})
    (f₀ : ∀ i, X₀ i ⟶ S₀) (g₀ : T₀ ⟶ S₀) :
    (sigmaPullbackIso X₀ f₀ g₀).inv ≫
        Limits.Sigma.desc (fun i =>
          Limits.pullback.fst (f₀ i) g₀ ≫ Limits.Sigma.ι X₀ i) =
      Limits.pullback.fst (Limits.Sigma.desc f₀) g₀ := by
  let h := sigmaPullbackIso_hom_fst X₀ f₀ g₀
  calc
    _ = (sigmaPullbackIso X₀ f₀ g₀).inv ≫
        ((sigmaPullbackIso X₀ f₀ g₀).hom ≫
          Limits.pullback.fst (Limits.Sigma.desc f₀) g₀) := by
            exact congrArg
              (fun z => (sigmaPullbackIso X₀ f₀ g₀).inv ≫ z) h.symm
    _ = _ := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem sigmaPullbackIso_inv_desc_snd {iota : Type}
    {S₀ T₀ : Scheme.{0}} (X₀ : iota → Scheme.{0})
    (f₀ : ∀ i, X₀ i ⟶ S₀) (g₀ : T₀ ⟶ S₀) :
    (sigmaPullbackIso X₀ f₀ g₀).inv ≫
        Limits.Sigma.desc (fun i => Limits.pullback.snd (f₀ i) g₀) =
      Limits.pullback.snd (Limits.Sigma.desc f₀) g₀ := by
  let h := sigmaPullbackIso_hom_snd X₀ f₀ g₀
  calc
    _ = (sigmaPullbackIso X₀ f₀ g₀).inv ≫
        ((sigmaPullbackIso X₀ f₀ g₀).hom ≫
          Limits.pullback.snd (Limits.Sigma.desc f₀) g₀) := by
            exact congrArg
              (fun z => (sigmaPullbackIso X₀ f₀ g₀).inv ≫ z) h.symm
    _ = _ := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-! ### Normal-flat extension of generic clopen decompositions

A healthy regular test scheme in Va3, 3.2.1--3.2.3 is regular (hence normal
and locally noetherian) and flat over the arithmetic DVR.  A locally
noetherian normal scheme is the disjoint union of its integral normal
components (Stacks Project, Tag 033N, Lemma 28.7.7; the noetherian form is
Tag 033M, Lemma 28.7.6).  Flatness rules out vertical components.  It follows
that a clopen partition of the generic fibre extends to a disjoint clopen
partition of the test scheme.

Pinned Mathlib has neither regular/normal scheme predicates nor the source
definition of healthy regularity (which quantifies over abelian schemes).
The following narrow theorem boundary therefore records exactly the actual
open-subscheme decomposition supplied by that argument.  It does not return
an extension morphism, an extension property, or an integral canonical
model. -/

/-- **Normal-flat generic-clopen extension for Va3 healthy regular tests.**

For a generic morphism to an actual scheme coproduct, the inverse images of
the coproduct summands extend from the generic fibre to pairwise disjoint
opens covering the actual test scheme.  Each open restriction is again a
healthy regular test, and its generic morphism lands in the corresponding
actual summand. -/
structure NormalFlatGenericClopenExtensionTheorem
    {O : Type} [CommRing O] (T : HealthyRegularTestClass O) : Prop where
  extend : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
    T.IsHealthyRegular fY →
    ∀ {ι : Type} (X : ι → Scheme.{0})
      (u : genericFibre fY ⟶ ∐ X),
      ∃ U : ι → Y.Opens,
        TopologicalSpace.IsOpenCover U ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        (∀ i, T.IsHealthyRegular ((U i).ι ≫ fY)) ∧
        ∀ i, Set.range
            (genericFibreMap (U i).ι rfl ≫ u).base ⊆
          Set.range (Limits.Sigma.ι X i).base

namespace NormalFlatGenericClopenExtensionTheorem

variable {O : Type} [CommRing O] {T : HealthyRegularTestClass O}

/-- The actual extended opens selected by the normal-flat theorem. -/
noncomputable def opens (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) : ι → Y.Opens :=
  Classical.choose (N.extend fY hY X u)

theorem opens_cover (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) :
    TopologicalSpace.IsOpenCover (N.opens fY hY X u) :=
  (Classical.choose_spec (N.extend fY hY X u)).1

theorem opens_pairwise (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) :
    Pairwise (fun i j => Disjoint
      (N.opens fY hY X u i) (N.opens fY hY X u j)) :=
  (Classical.choose_spec (N.extend fY hY X u)).2.1

theorem opens_healthy (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) (i : ι) :
    T.IsHealthyRegular ((N.opens fY hY X u i).ι ≫ fY) :=
  (Classical.choose_spec (N.extend fY hY X u)).2.2.1 i

theorem generic_range (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) (i : ι) :
    Set.range
        (genericFibreMap (N.opens fY hY X u i).ι rfl ≫ u).base ⊆
      Set.range (Limits.Sigma.ι X i).base :=
  (Classical.choose_spec (N.extend fY hY X u)).2.2.2 i

/-- The disjoint extended opens reassemble to the original test scheme. -/
noncomputable def sigmaOpensIso
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) :
    (∐ fun i => (N.opens fY hY X u i : Scheme.{0})) ≅ Y := by
  let U := N.opens fY hY X u
  let d := Limits.Sigma.desc fun i => (U i).ι
  haveI : IsOpenImmersion d := by
    apply isOpenImmersion_sigmaDesc
    intro i j hij
    simpa [Function.onFun_apply, ← TopologicalSpace.Opens.coe_disjoint] using
      (N.opens_pairwise fY hY X u hij)
  have hunion : (⋃ i, Set.range (U i).ι.base) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨i, hi⟩ := (N.opens_cover fY hY X u).exists_mem y
    exact Set.mem_iUnion.2 ⟨i, ⟨⟨y, hi⟩, rfl⟩⟩
  haveI : Surjective d :=
    Surjective.sigmaDesc_of_union_range_eq_univ hunion
  haveI : IsIso d :=
    (isIso_iff_isOpenImmersion_and_surjective d).2
      ⟨inferInstance, inferInstance⟩
  exact asIso d

@[reassoc (attr := simp)]
theorem sigma_ι_sigmaOpensIso_hom
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) (i : ι) :
    Limits.Sigma.ι
        (fun i => (N.opens fY hY X u i : Scheme.{0})) i ≫
      (N.sigmaOpensIso fY hY X u).hom =
        (N.opens fY hY X u i).ι := by
  simp [sigmaOpensIso]

@[reassoc (attr := simp)]
theorem sigmaOpensIso_hom_over
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) :
    (N.sigmaOpensIso fY hY X u).hom ≫ fY =
      Limits.Sigma.desc (fun i =>
        (N.opens fY hY X u i).ι ≫ fY) := by
  apply Limits.Sigma.hom_ext
  intro i
  simp

/-- Generic fibres of the extended clopen pieces reassemble to the generic
fibre of the original healthy regular test. -/
noncomputable def genericSigmaOpensIso
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) :
    (∐ fun i => genericFibre
      ((N.opens fY hY X u i).ι ≫ fY)) ≅ genericFibre fY :=
  sigmaPullbackIso
      (fun i => (N.opens fY hY X u i : Scheme.{0}))
      (fun i => (N.opens fY hY X u i).ι ≫ fY)
      (genericInclusion O) ≪≫
    genericFibreMapIso (N.sigmaOpensIso fY hY X u)
      (N.sigmaOpensIso_hom_over fY hY X u)

@[reassoc (attr := simp)]
theorem sigma_ι_genericSigmaOpensIso_hom
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) (i : ι) :
    Limits.Sigma.ι
        (fun i => genericFibre
          ((N.opens fY hY X u i).ι ≫ fY)) i ≫
      (N.genericSigmaOpensIso fY hY X u).hom =
        genericFibreMap (N.opens fY hY X u i).ι rfl := by
  apply genericFibre_hom_ext
  · simp only [genericSigmaOpensIso, Iso.trans_hom,
      genericFibreMapIso_hom, Category.assoc]
    rw [genericFibreMap_proj, genericFibreMap_proj]
    simp only [genericFibreProj]
    rw [sigmaPullbackIso_hom_fst_assoc]
    rw [Limits.Sigma.ι_desc_assoc, Category.assoc,
      sigma_ι_sigmaOpensIso_hom]
  · simp only [genericSigmaOpensIso, Iso.trans_hom,
      genericFibreMapIso_hom, Category.assoc]
    rw [genericFibreMap_struct, genericFibreMap_struct]
    simp only [genericFibreStruct]
    rw [sigmaPullbackIso_hom_snd]
    rw [Limits.Sigma.ι_desc]

/-- The generic morphism on one extended clopen piece, factored through the
corresponding actual coproduct summand. -/
noncomputable def genericPieceMap
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) (i : ι) :
    genericFibre ((N.opens fY hY X u i).ι ≫ fY) ⟶ X i :=
  IsOpenImmersion.lift (Limits.Sigma.ι X i)
    (genericFibreMap (N.opens fY hY X u i).ι rfl ≫ u)
    (N.generic_range fY hY X u i)

@[reassoc (attr := simp)]
theorem genericPieceMap_sigma_ι
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (u : genericFibre fY ⟶ ∐ X) (i : ι) :
    N.genericPieceMap fY hY X u i ≫ Limits.Sigma.ι X i =
      genericFibreMap (N.opens fY hY X u i).ι rfl ≫ u :=
  IsOpenImmersion.lift_fac _ _ _

/-- Each factored generic piece is a morphism over the common generic base. -/
theorem genericPieceMap_over
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY) {ι : Type} (X : ι → Scheme.{0})
    (xK : ∀ i, X i ⟶ genericBase O)
    (u : genericFibre fY ⟶ ∐ X)
    (hu : u ≫ Limits.Sigma.desc xK = genericFibreStruct fY)
    (i : ι) :
    N.genericPieceMap fY hY X u i ≫ xK i =
      genericFibreStruct ((N.opens fY hY X u i).ι ≫ fY) := by
  calc
    N.genericPieceMap fY hY X u i ≫ xK i =
        (N.genericPieceMap fY hY X u i ≫
          Limits.Sigma.ι X i) ≫ Limits.Sigma.desc xK := by
            rw [Category.assoc, Limits.Sigma.ι_desc]
    _ = (genericFibreMap (N.opens fY hY X u i).ι rfl ≫ u) ≫
          Limits.Sigma.desc xK := by
            rw [N.genericPieceMap_sigma_ι fY hY X u i]
    _ = genericFibreMap (N.opens fY hY X u i).ι rfl ≫
          genericFibreStruct fY := by rw [Category.assoc, hu]
    _ = genericFibreStruct
          ((N.opens fY hY X u i).ι ≫ fY) := by
            rw [genericFibreMap_struct]

end NormalFlatGenericClopenExtensionTheorem

/-! ### Represented connected components of locally Noetherian schemes

The common strict henselization is Noetherian by the narrow standard input
recorded on `Va3CommonStrictHenselization` (Stacks Project, Tag `07QL`).  The
following internal deductions implement the needed consequence of Tag `04MF`:
a locally Noetherian scheme is locally connected, so each of its genuine
topological connected components is represented by an actual open-and-closed
subscheme. -/

variable {X : Type v} [TopologicalSpace X]

/-- A Noetherian topological space is locally connected. -/
theorem noetherianSpace_locallyConnectedSpace [NoetherianSpace X] :
    LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro F hF x hx
  rw [connectedComponentIn_eq_image hx]
  let xF : F := ⟨x, hx⟩
  have hopen : IsOpen (connectedComponent xF) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let bad : Set (Set F) :=
      {Z | Z ∈ irreducibleComponents F ∧ y ∉ Z}
    have hbad : bad.Finite :=
      NoetherianSpace.finite_irreducibleComponents.subset (fun _ hZ => hZ.1)
    let V : Set F := (⋃₀ bad)ᶜ
    have hVopen : IsOpen V := by
      rw [isOpen_compl_iff]
      rw [Set.sUnion_eq_biUnion]
      exact hbad.isClosed_biUnion fun Z hZ =>
        isClosed_of_mem_irreducibleComponents Z hZ.1
    have hyV : y ∈ V := by
      intro hybad
      obtain ⟨Z, hZbad, hyZ⟩ := Set.mem_sUnion.mp hybad
      exact hZbad.2 hyZ
    have hVsub : V ⊆ connectedComponent y := by
      intro z hz
      let Z := irreducibleComponent z
      have hZmem : Z ∈ irreducibleComponents F :=
        irreducibleComponent_mem_irreducibleComponents z
      have hyZ : y ∈ Z := by
        by_contra hyZ
        exact hz (Set.mem_sUnion_of_mem mem_irreducibleComponent ⟨hZmem, hyZ⟩)
      exact hZmem.1.isConnected.subset_connectedComponent hyZ
        mem_irreducibleComponent
    exact Filter.mem_of_superset (hVopen.mem_nhds hyV) <| by
      simpa only [connectedComponent_eq hy] using hVsub
  exact hF.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp hopen

/-- The underlying topological space of a locally Noetherian scheme is
locally connected. -/
theorem isLocallyNoetherian_locallyConnectedSpace (X : Scheme.{0})
    [IsLocallyNoetherian X] : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hxU
  obtain ⟨y, hy⟩ := X.affineCover.covers x
  let Y := X.affineCover.X (X.affineCover.idx x)
  let f : Y ⟶ X := X.affineCover.f (X.affineCover.idx x)
  letI : IsLocallyNoetherian Y :=
    isLocallyNoetherian_of_isOpenImmersion f
  letI : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian
      ⟨⊤, isAffineOpen_top Y⟩
  letI : NoetherianSpace Y := noetherianSpace_of_isAffine
  letI : LocallyConnectedSpace Y :=
    noetherianSpace_locallyConnectedSpace
  have hUf : U ∈ nhds (f.base y) := by
    rw [show f.base y = x by exact hy]
    exact hxU
  have hpre : f.base ⁻¹' U ∈ nhds y :=
    f.continuous.continuousAt hUf
  obtain ⟨V, hVU, hVopen, hyV, hVconnected⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace Y) y _ hpre
  refine ⟨f.base '' V, ?_, f.isOpenEmbedding.isOpenMap V hVopen, ?_, ?_⟩
  · exact Set.image_subset_iff.2 hVU
  · exact ⟨y, hyV, hy⟩
  · exact hVconnected.image f.base f.continuous.continuousOn

/-- The open-and-closed subscheme representing the genuine connected
component of an actual point. -/
noncomputable def representedConnectedComponent (X : Scheme.{0})
    [LocallyConnectedSpace X] (x : X) : SchemeConnectedComponent X := by
  let U : X.Opens := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let i : (U : Scheme) ⟶ X := U.ι
  letI : IsClosedImmersion i := by
    apply IsClosedImmersion.of_isPreimmersion
    simpa only [i, Scheme.Opens.range_ι] using
      (isClosed_connectedComponent (x := x))
  exact
    { carrier := U
      inclusion := i
      point := ⟨x, mem_connectedComponent⟩
      range_eq_connectedComponent := by
        simpa [i, U] }

/-- A chosen point representing a topological connected-component class. -/
noncomputable def connectedComponentRepresentative (X : Scheme.{0})
    (c : _root_.ConnectedComponents X) : X :=
  Classical.choose (_root_.ConnectedComponents.surjective_coe c)

@[simp]
theorem connectedComponentRepresentative_class (X : Scheme.{0})
    (c : _root_.ConnectedComponents X) :
    ((connectedComponentRepresentative X c : X) :
      _root_.ConnectedComponents X) = c :=
  Classical.choose_spec (_root_.ConnectedComponents.surjective_coe c)

/-- The represented connected component indexed by its actual topological
connected-component class. -/
noncomputable def representedConnectedComponents (X : Scheme.{0})
    [LocallyConnectedSpace X] (c : _root_.ConnectedComponents X) :
    SchemeConnectedComponent X :=
  representedConnectedComponent X (connectedComponentRepresentative X c)

/-- The family of represented connected components covers the scheme. -/
theorem representedConnectedComponents_cover (X : Scheme.{0})
    [LocallyConnectedSpace X] :
    (⋃ c : _root_.ConnectedComponents X,
      Set.range (representedConnectedComponents X c).inclusion.base) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  apply Set.mem_iUnion.2
  refine ⟨(x : _root_.ConnectedComponents X), ?_⟩
  rw [(representedConnectedComponents X _).range_eq_connectedComponent]
  have hclass : connectedComponent
      (connectedComponentRepresentative X (x : _root_.ConnectedComponents X)) =
        connectedComponent x :=
    _root_.ConnectedComponents.coe_eq_coe.mp
      (connectedComponentRepresentative_class X
        (x : _root_.ConnectedComponents X))
  change x ∈ connectedComponent
    (connectedComponentRepresentative X (x : _root_.ConnectedComponents X))
  rw [hclass]
  exact mem_connectedComponent

/-- Distinct represented connected-component classes have disjoint ranges. -/
theorem representedConnectedComponents_pairwise (X : Scheme.{0})
    [LocallyConnectedSpace X] : Pairwise fun c d :
      _root_.ConnectedComponents X =>
      Disjoint (Set.range (representedConnectedComponents X c).inclusion.base)
        (Set.range (representedConnectedComponents X d).inclusion.base) := by
  intro c d hcd
  rw [(representedConnectedComponents X c).range_eq_connectedComponent,
    (representedConnectedComponents X d).range_eq_connectedComponent]
  apply connectedComponent_disjoint
  intro heq
  apply hcd
  rw [← connectedComponentRepresentative_class X c,
    ← connectedComponentRepresentative_class X d]
  exact _root_.ConnectedComponents.coe_eq_coe.2 heq

/-- A represented connected component transported through a scheme
isomorphism. -/
noncomputable def SchemeConnectedComponent.mapIso {X Y : Scheme.{0}}
    (C : SchemeConnectedComponent X) (e : X ≅ Y) :
    SchemeConnectedComponent Y where
  carrier := C.carrier
  inclusion := C.inclusion ≫ e.hom
  isOpenImmersion := by infer_instance
  isClosedImmersion := by infer_instance
  point := C.point
  range_eq_connectedComponent := by
    change Set.range (e.hom.base ∘ C.inclusion.base) =
      connectedComponent (e.hom.base (C.inclusion.base C.point))
    rw [Set.range_comp, C.range_eq_connectedComponent]
    have h := (Scheme.homeoOfIso e).image_connectedComponentIn
      (s := Set.univ) (x := C.inclusion.base C.point) (Set.mem_univ _)
    rw [Set.image_univ,
      Set.range_eq_univ.mpr (Scheme.homeoOfIso e).surjective,
      connectedComponentIn_univ] at h
    simpa only [connectedComponentIn_univ, Scheme.coe_homeoOfIso] using h

/-- Transporting a covering family of represented components through an
isomorphism again gives a covering family. -/
theorem SchemeConnectedComponent.mapIso_cover {X Y : Scheme.{0}}
    {iota : Type} (C : iota → SchemeConnectedComponent X) (e : X ≅ Y)
    (hC : (⋃ i, Set.range (C i).inclusion.base) = Set.univ) :
    (⋃ i, Set.range
      (ICMGeometry.SchemeConnectedComponent.mapIso (C i) e).inclusion.base) =
        Set.univ := by
  rw [Set.eq_univ_iff_forall] at hC ⊢
  intro y
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp (hC (e.inv.base y))
  apply Set.mem_iUnion.2
  refine ⟨i, ⟨x, ?_⟩⟩
  change e.hom.base ((C i).inclusion.base x) = y
  rw [hx]
  exact (Scheme.homeoOfIso e).apply_symm_apply y

/-- The connected-component class induced by a scheme morphism. -/
noncomputable def mappedConnectedComponentIndex {X Y : Scheme.{0}}
    (f : X ⟶ Y) :
    _root_.ConnectedComponents X → _root_.ConnectedComponents Y :=
  f.continuous.connectedComponentsMap

@[simp]
theorem mappedConnectedComponentIndex_mk {X Y : Scheme.{0}}
    (f : X ⟶ Y) (x : X) :
    mappedConnectedComponentIndex f (x : _root_.ConnectedComponents X) =
      (f.base x : _root_.ConnectedComponents Y) := by
  simp [mappedConnectedComponentIndex,
    Continuous.connectedComponentsMap]

/-- A represented source component maps into the canonically represented
target component selected by the induced map on connected-component classes. -/
theorem representedConnectedComponents_map_range {X Y : Scheme.{0}}
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
    (f : X ⟶ Y) (c : _root_.ConnectedComponents X) :
    Set.range
        ((representedConnectedComponents X c).inclusion ≫ f).base ⊆
      Set.range
        (representedConnectedComponents Y
          (mappedConnectedComponentIndex f c)).inclusion.base := by
  change Set.range
      (f.base ∘ (representedConnectedComponents X c).inclusion.base) ⊆ _
  rw [Set.range_comp,
    (representedConnectedComponents X c).range_eq_connectedComponent,
    (representedConnectedComponents Y
      (mappedConnectedComponentIndex f c)).range_eq_connectedComponent]
  let x := connectedComponentRepresentative X c
  have hcX : (x : _root_.ConnectedComponents X) = c :=
    connectedComponentRepresentative_class X c
  have hcY :
      ((f.base x : Y) : _root_.ConnectedComponents Y) =
        mappedConnectedComponentIndex f c := by
    rw [← hcX]
    rfl
  have hcomponents : connectedComponent (f.base x) =
      connectedComponent
        (connectedComponentRepresentative Y
          (mappedConnectedComponentIndex f c)) := by
    apply _root_.ConnectedComponents.coe_eq_coe.mp
    rw [connectedComponentRepresentative_class]
    exact hcY
  change f.base '' connectedComponent x ⊆
    connectedComponent
      (connectedComponentRepresentative Y
        (mappedConnectedComponentIndex f c))
  rw [← hcomponents]
  exact f.continuous.image_connectedComponent_subset x

/-- Restriction of a scheme morphism to the canonically mapped represented
connected components. -/
noncomputable def representedConnectedComponentsMap {X Y : Scheme.{0}}
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
    (f : X ⟶ Y) (c : _root_.ConnectedComponents X) :
    (representedConnectedComponents X c).carrier ⟶
      (representedConnectedComponents Y
        (mappedConnectedComponentIndex f c)).carrier :=
  IsOpenImmersion.lift
    (representedConnectedComponents Y
      (mappedConnectedComponentIndex f c)).inclusion
    ((representedConnectedComponents X c).inclusion ≫ f)
    (representedConnectedComponents_map_range f c)

@[reassoc (attr := simp)]
theorem representedConnectedComponentsMap_comp {X Y : Scheme.{0}}
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
    (f : X ⟶ Y) (c : _root_.ConnectedComponents X) :
    representedConnectedComponentsMap f c ≫
        (representedConnectedComponents Y
          (mappedConnectedComponentIndex f c)).inclusion =
      (representedConnectedComponents X c).inclusion ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

/-- An open-and-closed immersion identifies every represented source
connected component with the canonically selected target component. -/
theorem representedConnectedComponentsMap_isIso_of_open_closed
    {X Y : Scheme.{0}} [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
    (f : X ⟶ Y) [IsOpenImmersion f] [IsClosedImmersion f]
    (c : _root_.ConnectedComponents X) :
    IsIso (representedConnectedComponentsMap f c) := by
  letI : ConnectedSpace (representedConnectedComponents X c).carrier :=
    (representedConnectedComponents X c).connectedSpace
  letI : ConnectedSpace
      (representedConnectedComponents Y
        (mappedConnectedComponentIndex f c)).carrier :=
    (representedConnectedComponents Y
      (mappedConnectedComponentIndex f c)).connectedSpace
  let h := representedConnectedComponentsMap f c
  have hcomp : h ≫
      (representedConnectedComponents Y
        (mappedConnectedComponentIndex f c)).inclusion =
      (representedConnectedComponents X c).inclusion ≫ f :=
    representedConnectedComponentsMap_comp f c
  letI : IsOpenImmersion h := by
    haveI : IsOpenImmersion (h ≫
        (representedConnectedComponents Y
          (mappedConnectedComponentIndex f c)).inclusion) := by
      rw [hcomp]
      infer_instance
    exact IsOpenImmersion.of_comp h
      (representedConnectedComponents Y
        (mappedConnectedComponentIndex f c)).inclusion
  letI : IsClosedImmersion h := by
    haveI : IsClosedImmersion (h ≫
        (representedConnectedComponents Y
          (mappedConnectedComponentIndex f c)).inclusion) := by
      rw [hcomp]
      infer_instance
    exact IsClosedImmersion.of_comp
      (f := h)
      (g := (representedConnectedComponents Y
        (mappedConnectedComponentIndex f c)).inclusion)
  have hrange : Set.range h.base = Set.univ := by
    have hc : IsClopen (Set.range h.base) :=
      ⟨h.isClosedEmbedding.isClosed_range,
        h.isOpenEmbedding.isOpen_range⟩
    exact hc.eq_univ (Set.range_nonempty h.base)
  haveI : Surjective h := ⟨Set.range_eq_univ.mp hrange⟩
  exact (isIso_iff_isOpenImmersion_and_surjective h).2
    ⟨inferInstance, inferInstance⟩

/-- The image of a represented source component under an open-and-closed
immersion is exactly its canonically selected target component. -/
theorem representedConnectedComponents_map_range_eq_of_open_closed
    {X Y : Scheme.{0}} [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
    (f : X ⟶ Y) [IsOpenImmersion f] [IsClosedImmersion f]
    (c : _root_.ConnectedComponents X) :
    Set.range ((representedConnectedComponents X c).inclusion ≫ f).base =
      Set.range
        (representedConnectedComponents Y
          (mappedConnectedComponentIndex f c)).inclusion.base := by
  let h := representedConnectedComponentsMap f c
  letI : IsIso h :=
    representedConnectedComponentsMap_isIso_of_open_closed f c
  have hcomp := representedConnectedComponentsMap_comp f c
  rw [← hcomp]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨h.base x, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (inferInstance : Surjective h).surj z
    exact ⟨x, rfl⟩

/-- An open-and-closed immersion is injective on genuine connected-component
classes. -/
theorem mappedConnectedComponentIndex_injective_of_open_closed
    {X Y : Scheme.{0}} [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
    (f : X ⟶ Y) [IsOpenImmersion f] [IsClosedImmersion f] :
    Function.Injective (mappedConnectedComponentIndex f) := by
  intro c d hcd
  have hc := representedConnectedComponents_map_range_eq_of_open_closed f c
  have hd := representedConnectedComponents_map_range_eq_of_open_closed f d
  rw [hcd] at hc
  have himage :
      f.base '' Set.range
          (representedConnectedComponents X c).inclusion.base =
        f.base '' Set.range
          (representedConnectedComponents X d).inclusion.base := by
    change Set.range
        (f.base ∘ (representedConnectedComponents X c).inclusion.base) = _ at hc
    change Set.range
        (f.base ∘ (representedConnectedComponents X d).inclusion.base) = _ at hd
    simpa only [Set.range_comp] using hc.trans hd.symm
  have hrange :
      Set.range (representedConnectedComponents X c).inclusion.base =
        Set.range (representedConnectedComponents X d).inclusion.base := by
    exact (Set.image_injective.mpr f.isOpenEmbedding.injective) himage
  rw [← connectedComponentRepresentative_class X c,
    ← connectedComponentRepresentative_class X d]
  apply _root_.ConnectedComponents.coe_eq_coe.mpr
  simpa only [
    (representedConnectedComponents X c).range_eq_connectedComponent,
    (representedConnectedComponents X d).range_eq_connectedComponent]
    using hrange

/-- A summand of an actual scheme coproduct has closed underlying image.
This is the topological half of the fact that coproduct summands are clopen. -/
theorem isClosed_range_sigma_ι {iota : Type} (M : iota → Scheme.{0})
    (i : iota) :
    IsClosed (Set.range (Limits.Sigma.ι M i).base) := by
  have h : Set.range (Limits.Sigma.ι M i).base =
      (sigmaMk M) '' Set.range (Sigma.mk i) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨i, x⟩, ⟨x, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by simp⟩
  rw [h]
  exact (sigmaMk M).isClosed_image.mpr isClosed_range_sigmaMk

/-- A continuous map whose restriction along a dense map lands in a closed
subset already lands in that subset everywhere. -/
theorem range_subset_closed_of_denseRange
    {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {g : A → B} {w : B → C} {s : Set C}
    (hg : DenseRange g) (hw : Continuous w) (hs : IsClosed s)
    (hgw : Set.range (w ∘ g) ⊆ s) : Set.range w ⊆ s := by
  have hrange : Set.range g ⊆ w ⁻¹' s := by
    rintro _ ⟨a, rfl⟩
    exact hgw ⟨a, rfl⟩
  have hclosure : closure (Set.range g) ⊆ w ⁻¹' s :=
    closure_minimal hrange (hs.preimage hw)
  rw [hg.closure_range] at hclosure
  rintro _ ⟨b, rfl⟩
  exact hclosure (Set.mem_univ b)

/-- Scheme-morphism form of `range_subset_closed_of_denseRange`: a
factorization after a dense map through a closed-image morphism forces the
whole morphism to factor set-theoretically through that image. -/
theorem scheme_range_subset_closed_of_denseRange_fac
    {X Y Z W : Scheme.{0}} (g : X ⟶ Y) (hg : DenseRange g.base)
    (w : Y ⟶ Z) (j : W ⟶ Z) (hj : IsClosed (Set.range j.base))
    (a : X ⟶ W) (hfac : g ≫ w = a ≫ j) :
    Set.range w.base ⊆ Set.range j.base := by
  apply range_subset_closed_of_denseRange hg w.continuous hj
  rintro _ ⟨x, rfl⟩
  refine ⟨a.base x, ?_⟩
  simpa only [Scheme.Hom.comp_apply] using
    (congrArg (fun k : X ⟶ Z => k x) hfac).symm

/-- Componentwise extension over a normal-flat generic clopen decomposition.
This is the existence half of the coproduct EP argument implicit in Va3,
Lemma 6.2.3 after the invocation of 3.3.2. -/
theorem exists_extension_sigma_of_normalFlatGenericClopen
    {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    (N : NormalFlatGenericClopenExtensionTheorem T)
    {ι : Type} (M : ι → Scheme.{0})
    (fM : ∀ i, M i ⟶ baseScheme O)
    (hEP : ∀ i, HasExtensionProperty T (fM i))
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY)
    (u : genericFibre fY ⟶ genericFibre (Limits.Sigma.desc fM))
    (hu : u ≫ genericFibreStruct (Limits.Sigma.desc fM) =
      genericFibreStruct fY) :
    ∃ (v : Y ⟶ ∐ M) (hv : v ≫ Limits.Sigma.desc fM = fY),
      genericFibreMap v hv = u := by
  let X : ι → Scheme.{0} := fun i => genericFibre (fM i)
  let e : (∐ X) ≅ genericFibre (Limits.Sigma.desc fM) :=
    sigmaPullbackIso M fM (genericInclusion O)
  let uSigma : genericFibre fY ⟶ ∐ X := u ≫ e.inv
  have heInvSnd : e.inv ≫
      Limits.Sigma.desc (fun i => genericFibreStruct (fM i)) =
        genericFibreStruct (Limits.Sigma.desc fM) := by
    let h := sigmaPullbackIso_hom_snd M fM (genericInclusion O)
    change (sigmaPullbackIso M fM (genericInclusion O)).inv ≫
        Limits.Sigma.desc (fun i =>
          Limits.pullback.snd (fM i) (genericInclusion O)) =
      Limits.pullback.snd (Limits.Sigma.desc fM) (genericInclusion O)
    calc
      _ = (sigmaPullbackIso M fM (genericInclusion O)).inv ≫
          ((sigmaPullbackIso M fM (genericInclusion O)).hom ≫
            Limits.pullback.snd (Limits.Sigma.desc fM)
              (genericInclusion O)) := by
                exact congrArg
                  (fun z => (sigmaPullbackIso M fM
                    (genericInclusion O)).inv ≫ z) h.symm
      _ = _ := by
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have huSigma : uSigma ≫
      Limits.Sigma.desc (fun i => genericFibreStruct (fM i)) =
        genericFibreStruct fY := by
    simp only [uSigma, Category.assoc, heInvSnd, hu]
  let U := N.opens fY hY X uSigma
  let fU : ∀ i, (U i : Scheme.{0}) ⟶ baseScheme O :=
    fun i => (U i).ι ≫ fY
  let uPiece : ∀ i, genericFibre (fU i) ⟶ genericFibre (fM i) :=
    fun i => N.genericPieceMap fY hY X uSigma i
  have huPiece (i : ι) : uPiece i ≫ genericFibreStruct (fM i) =
      genericFibreStruct (fU i) := by
    exact N.genericPieceMap_over fY hY X
      (fun i => genericFibreStruct (fM i)) uSigma huSigma i
  have hex (i : ι) :
      ∃ (v : (U i : Scheme.{0}) ⟶ M i) (hv : v ≫ fM i = fU i),
        genericFibreMap v hv = uPiece i :=
    (hEP i).exists_extension (fU i)
      (N.opens_healthy fY hY X uSigma i) (uPiece i) (huPiece i)
  choose vPiece hvPiece hvPieceGeneric using hex
  let vSigma : (∐ fun i => (U i : Scheme.{0})) ⟶ ∐ M :=
    Limits.Sigma.desc fun i => vPiece i ≫ Limits.Sigma.ι M i
  let eU : (∐ fun i => (U i : Scheme.{0})) ≅ Y :=
    N.sigmaOpensIso fY hY X uSigma
  let v : Y ⟶ ∐ M := eU.inv ≫ vSigma
  have hv : v ≫ Limits.Sigma.desc fM = fY := by
    apply (cancel_epi eU.hom).mp
    apply Limits.Sigma.hom_ext
    intro i
    simp only [v, vSigma, Category.assoc, Iso.hom_inv_id_assoc,
      Limits.Sigma.ι_desc_assoc]
    rw [Limits.Sigma.ι_desc]
    dsimp only [eU, U]
    rw [N.sigma_ι_sigmaOpensIso_hom_assoc fY hY X uSigma i fY]
    exact hvPiece i
  have hUv (i : ι) : (U i).ι ≫ v =
      vPiece i ≫ Limits.Sigma.ι M i := by
    dsimp only [U, v, eU]
    rw [← N.sigma_ι_sigmaOpensIso_hom fY hY X uSigma i]
    simp only [vSigma, Category.assoc, Iso.hom_inv_id_assoc,
      Limits.Sigma.ι_desc]
  have heInvFst : e.inv ≫
      Limits.Sigma.desc (fun i =>
        genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) =
        genericFibreProj (Limits.Sigma.desc fM) := by
    let h := sigmaPullbackIso_hom_fst M fM (genericInclusion O)
    change (sigmaPullbackIso M fM (genericInclusion O)).inv ≫
        Limits.Sigma.desc (fun i =>
          Limits.pullback.fst (fM i) (genericInclusion O) ≫
            Limits.Sigma.ι M i) =
      Limits.pullback.fst (Limits.Sigma.desc fM) (genericInclusion O)
    calc
      _ = (sigmaPullbackIso M fM (genericInclusion O)).inv ≫
          ((sigmaPullbackIso M fM (genericInclusion O)).hom ≫
            Limits.pullback.fst (Limits.Sigma.desc fM)
              (genericInclusion O)) := by
                exact congrArg
                  (fun z => (sigmaPullbackIso M fM
                    (genericInclusion O)).inv ≫ z) h.symm
      _ = _ := by
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨v, hv, ?_⟩
  apply genericFibre_hom_ext
  · apply (cancel_epi (N.genericSigmaOpensIso fY hY X uSigma).hom).mp
    apply Limits.Sigma.hom_ext
    intro i
    simp only [N.sigma_ι_genericSigmaOpensIso_hom_assoc fY hY X uSigma]
    calc
      genericFibreMap (U i).ι rfl ≫ genericFibreMap v hv ≫
          genericFibreProj (Limits.Sigma.desc fM) =
          genericFibreMap (U i).ι rfl ≫ genericFibreProj fY ≫ v := by
            simpa only [Category.assoc] using congrArg
              (fun z => genericFibreMap (U i).ι rfl ≫ z)
              (genericFibreMap_proj v hv)
      _ =
          genericFibreProj (fU i) ≫ (U i).ι ≫ v := by
            simpa only [Category.assoc] using congrArg (fun z => z ≫ v)
              (genericFibreMap_proj (U i).ι rfl)
      _ = genericFibreProj (fU i) ≫ vPiece i ≫
          Limits.Sigma.ι M i := by rw [hUv i]
      _ = genericFibreMap (vPiece i) (hvPiece i) ≫
          genericFibreProj (fM i) ≫ Limits.Sigma.ι M i := by
            simpa only [Category.assoc] using congrArg
              (fun z => z ≫ Limits.Sigma.ι M i)
              (genericFibreMap_proj (vPiece i) (hvPiece i)).symm
      _ = uPiece i ≫ genericFibreProj (fM i) ≫
          Limits.Sigma.ι M i := by rw [hvPieceGeneric i]
      _ = (uPiece i ≫ Limits.Sigma.ι X i) ≫
          Limits.Sigma.desc (fun i =>
            genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) := by
              simp [X]
      _ = (genericFibreMap (U i).ι rfl ≫ uSigma) ≫
          Limits.Sigma.desc (fun i =>
            genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) := by
              rw [N.genericPieceMap_sigma_ι fY hY X uSigma i]
      _ = genericFibreMap (U i).ι rfl ≫ u ≫ e.inv ≫
          Limits.Sigma.desc (fun i =>
            genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) := by rfl
      _ = genericFibreMap (U i).ι rfl ≫ u ≫
          genericFibreProj (Limits.Sigma.desc fM) := by
            rw [heInvFst]
  · rw [genericFibreMap_struct, hu]

/-- Uniqueness for the componentwise coproduct extension.  Density of the
generic fibre forces the restriction of either candidate to each extended
clopen piece to land in the corresponding actual coproduct summand; the
component EP then gives equality on that piece. -/
theorem hom_ext_sigma_of_normalFlatGenericClopen
    {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    (N : NormalFlatGenericClopenExtensionTheorem T)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    {iota : Type} (M : iota → Scheme.{0})
    (fM : ∀ i, M i ⟶ baseScheme O)
    (hEP : ∀ i, HasExtensionProperty T (fM i))
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hY : T.IsHealthyRegular fY)
    {v w : Y ⟶ ∐ M}
    (hv : v ≫ Limits.Sigma.desc fM = fY)
    (hw : w ≫ Limits.Sigma.desc fM = fY)
    (hgeneric : genericFibreMap v hv = genericFibreMap w hw) :
    v = w := by
  let X : iota → Scheme.{0} := fun i => genericFibre (fM i)
  let e : (∐ X) ≅ genericFibre (Limits.Sigma.desc fM) :=
    sigmaPullbackIso M fM (genericInclusion O)
  let uSigma : genericFibre fY ⟶ ∐ X := genericFibreMap v hv ≫ e.inv
  let U := N.opens fY hY X uSigma
  let fU : ∀ i, (U i : Scheme.{0}) ⟶ baseScheme O :=
    fun i => (U i).ι ≫ fY
  let uPiece : ∀ i, genericFibre (fU i) ⟶ genericFibre (fM i) :=
    fun i => N.genericPieceMap fY hY X uSigma i
  have heInvFst : e.inv ≫
      Limits.Sigma.desc (fun i =>
        genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) =
      genericFibreProj (Limits.Sigma.desc fM) := by
    exact sigmaPullbackIso_inv_desc_fst M fM (genericInclusion O)
  have hgenericV (i : iota) :
      genericFibreProj (fU i) ≫ (U i).ι ≫ v =
        uPiece i ≫ genericFibreProj (fM i) ≫
          Limits.Sigma.ι M i := by
    calc
      genericFibreProj (fU i) ≫ (U i).ι ≫ v =
          genericFibreMap (U i).ι rfl ≫ genericFibreProj fY ≫ v := by
            simpa only [Category.assoc] using congrArg (fun z => z ≫ v)
              (genericFibreMap_proj (U i).ι rfl).symm
      _ = genericFibreMap (U i).ι rfl ≫
          genericFibreMap v hv ≫
            genericFibreProj (Limits.Sigma.desc fM) := by
              simpa only [Category.assoc] using congrArg
                (fun z => genericFibreMap (U i).ι rfl ≫ z)
                (genericFibreMap_proj v hv).symm
      _ = genericFibreMap (U i).ι rfl ≫
          genericFibreMap v hv ≫ e.inv ≫
            Limits.Sigma.desc (fun i =>
              genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) := by
                rw [heInvFst]
      _ = (genericFibreMap (U i).ι rfl ≫ uSigma) ≫
          Limits.Sigma.desc (fun i =>
            genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) := by rfl
      _ = (uPiece i ≫ Limits.Sigma.ι X i) ≫
          Limits.Sigma.desc (fun i =>
            genericFibreProj (fM i) ≫ Limits.Sigma.ι M i) := by
              rw [N.genericPieceMap_sigma_ι fY hY X uSigma i]
      _ = uPiece i ≫ genericFibreProj (fM i) ≫
          Limits.Sigma.ι M i := by simp [X]
  have hgenericW (i : iota) :
      genericFibreProj (fU i) ≫ (U i).ι ≫ w =
        uPiece i ≫ genericFibreProj (fM i) ≫
          Limits.Sigma.ι M i := by
    calc
      genericFibreProj (fU i) ≫ (U i).ι ≫ w =
          genericFibreMap (U i).ι rfl ≫ genericFibreProj fY ≫ w := by
            simpa only [Category.assoc] using congrArg (fun z => z ≫ w)
              (genericFibreMap_proj (U i).ι rfl).symm
      _ = genericFibreMap (U i).ι rfl ≫
          genericFibreMap w hw ≫
            genericFibreProj (Limits.Sigma.desc fM) := by
              simpa only [Category.assoc] using congrArg
                (fun z => genericFibreMap (U i).ι rfl ≫ z)
                (genericFibreMap_proj w hw).symm
      _ = genericFibreMap (U i).ι rfl ≫
          genericFibreMap v hv ≫
            genericFibreProj (Limits.Sigma.desc fM) := by rw [hgeneric]
      _ = genericFibreMap (U i).ι rfl ≫
          genericFibreProj fY ≫ v := by
            simpa only [Category.assoc] using congrArg
              (fun z => genericFibreMap (U i).ι rfl ≫ z)
              (genericFibreMap_proj v hv)
      _ = genericFibreProj (fU i) ≫ (U i).ι ≫ v := by
            simpa only [Category.assoc] using congrArg (fun z => z ≫ v)
              (genericFibreMap_proj (U i).ι rfl)
      _ = uPiece i ≫ genericFibreProj (fM i) ≫
          Limits.Sigma.ι M i := hgenericV i
  have hvRange (i : iota) : Set.range ((U i).ι ≫ v).base ⊆
      Set.range (Limits.Sigma.ι M i).base :=
    scheme_range_subset_closed_of_denseRange_fac
      (genericFibreProj (fU i))
      (genericDense (fU i) (N.opens_healthy fY hY X uSigma i))
      ((U i).ι ≫ v) (Limits.Sigma.ι M i)
      (isClosed_range_sigma_ι M i)
      (uPiece i ≫ genericFibreProj (fM i))
      (by simpa only [Category.assoc] using hgenericV i)
  have hwRange (i : iota) : Set.range ((U i).ι ≫ w).base ⊆
      Set.range (Limits.Sigma.ι M i).base :=
    scheme_range_subset_closed_of_denseRange_fac
      (genericFibreProj (fU i))
      (genericDense (fU i) (N.opens_healthy fY hY X uSigma i))
      ((U i).ι ≫ w) (Limits.Sigma.ι M i)
      (isClosed_range_sigma_ι M i)
      (uPiece i ≫ genericFibreProj (fM i))
      (by simpa only [Category.assoc] using hgenericW i)
  let vPiece (i : iota) : (U i : Scheme.{0}) ⟶ M i :=
    IsOpenImmersion.lift (Limits.Sigma.ι M i) ((U i).ι ≫ v) (hvRange i)
  let wPiece (i : iota) : (U i : Scheme.{0}) ⟶ M i :=
    IsOpenImmersion.lift (Limits.Sigma.ι M i) ((U i).ι ≫ w) (hwRange i)
  have hvPieceFac (i : iota) : vPiece i ≫ Limits.Sigma.ι M i =
      (U i).ι ≫ v := IsOpenImmersion.lift_fac _ _ _
  have hwPieceFac (i : iota) : wPiece i ≫ Limits.Sigma.ι M i =
      (U i).ι ≫ w := IsOpenImmersion.lift_fac _ _ _
  have hvPieceOver (i : iota) : vPiece i ≫ fM i = fU i := by
    calc
      vPiece i ≫ fM i =
          (vPiece i ≫ Limits.Sigma.ι M i) ≫
            Limits.Sigma.desc fM := by
              rw [Category.assoc, Limits.Sigma.ι_desc]
      _ = ((U i).ι ≫ v) ≫ Limits.Sigma.desc fM := by
        rw [hvPieceFac i]
      _ = (U i).ι ≫ fY := by rw [Category.assoc, hv]
      _ = fU i := rfl
  have hwPieceOver (i : iota) : wPiece i ≫ fM i = fU i := by
    calc
      wPiece i ≫ fM i =
          (wPiece i ≫ Limits.Sigma.ι M i) ≫
            Limits.Sigma.desc fM := by
              rw [Category.assoc, Limits.Sigma.ι_desc]
      _ = ((U i).ι ≫ w) ≫ Limits.Sigma.desc fM := by
        rw [hwPieceFac i]
      _ = (U i).ι ≫ fY := by rw [Category.assoc, hw]
      _ = fU i := rfl
  have hPieceGeneric (i : iota) :
      genericFibreMap (vPiece i) (hvPieceOver i) =
        genericFibreMap (wPiece i) (hwPieceOver i) := by
    apply genericFibre_hom_ext
    · apply (cancel_mono (Limits.Sigma.ι M i)).mp
      calc
        genericFibreMap (vPiece i) (hvPieceOver i) ≫
            genericFibreProj (fM i) ≫ Limits.Sigma.ι M i =
          genericFibreProj (fU i) ≫ vPiece i ≫
            Limits.Sigma.ι M i := by
              simpa only [Category.assoc] using congrArg
                (fun z => z ≫ Limits.Sigma.ι M i)
                (genericFibreMap_proj (vPiece i) (hvPieceOver i))
        _ = genericFibreProj (fU i) ≫ (U i).ι ≫ v := by
          rw [hvPieceFac i]
        _ = uPiece i ≫ genericFibreProj (fM i) ≫
            Limits.Sigma.ι M i := hgenericV i
        _ = genericFibreProj (fU i) ≫ (U i).ι ≫ w :=
          (hgenericW i).symm
        _ = genericFibreProj (fU i) ≫ wPiece i ≫
            Limits.Sigma.ι M i := by rw [hwPieceFac i]
        _ = genericFibreMap (wPiece i) (hwPieceOver i) ≫
            genericFibreProj (fM i) ≫ Limits.Sigma.ι M i := by
              simpa only [Category.assoc] using congrArg
                (fun z => z ≫ Limits.Sigma.ι M i)
                (genericFibreMap_proj (wPiece i) (hwPieceOver i)).symm
    · simp
  have hPiece (i : iota) : vPiece i = wPiece i :=
    (hEP i).hom_ext (N.opens_healthy fY hY X uSigma i)
      (hvPieceOver i) (hwPieceOver i) (hPieceGeneric i)
  let eU : (∐ fun i => (U i : Scheme.{0})) ≅ Y :=
    N.sigmaOpensIso fY hY X uSigma
  apply (cancel_epi eU.hom).mp
  apply Limits.Sigma.hom_ext
  intro i
  calc
    Limits.Sigma.ι (fun i => (U i : Scheme.{0})) i ≫ eU.hom ≫ v =
        (U i).ι ≫ v := by
          dsimp only [eU, U]
          rw [N.sigma_ι_sigmaOpensIso_hom_assoc]
    _ = vPiece i ≫ Limits.Sigma.ι M i := (hvPieceFac i).symm
    _ = wPiece i ≫ Limits.Sigma.ι M i := by rw [hPiece i]
    _ = (U i).ι ≫ w := hwPieceFac i
    _ = Limits.Sigma.ι (fun i => (U i : Scheme.{0})) i ≫ eU.hom ≫ w := by
      dsimp only [eU, U]
      rw [N.sigma_ι_sigmaOpensIso_hom_assoc]

/-- The disjoint union of models with EP again has EP for healthy regular
tests, once Va3's normal-flat extension of generic clopen components and
generic-fibre density are available. -/
theorem hasExtensionProperty_sigma_of_normalFlatGenericClopen
    {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    (N : NormalFlatGenericClopenExtensionTheorem T)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    {iota : Type} (M : iota → Scheme.{0})
    (fM : ∀ i, M i ⟶ baseScheme O)
    (hEP : ∀ i, HasExtensionProperty T (fM i)) :
    HasExtensionProperty T (Limits.Sigma.desc fM) := by
  intro Y fY hY u hu
  obtain ⟨v, hv, hvu⟩ :=
    exists_extension_sigma_of_normalFlatGenericClopen
      N M fM hEP fY hY u hu
  refine ⟨⟨v, hv⟩, hvu, ?_⟩
  rintro ⟨w, hw⟩ hwu
  apply Subtype.ext
  exact (hom_ext_sigma_of_normalFlatGenericClopen
    N genericDense M fM hEP fY hY (v := v) (w := w)
      hv hw (hvu.trans hwu.symm)).symm

end ICMGeometry

namespace ICMBaseChange

/-- Base change transports an actual isomorphism of schemes over the old
base to an actual isomorphism over the new base.  This is the categorical
pullback construction used below for Mumford's comparison after passage to
the common strict henselization. -/
noncomputable def baseChangeIso
    {O O' : Type} [CommRing O] [CommRing O']
    (B : ArithmeticBaseMap O O')
    {M N : Scheme.{0}}
    {fM : M ⟶ ICMGeometry.baseScheme O}
    {fN : N ⟶ ICMGeometry.baseScheme O}
    (e : M ≅ N) (he : e.hom ≫ fN = fM) :
    baseChangeModel B fM ≅ baseChangeModel B fN := by
  have heInv : e.inv ≫ fM = fN := by
    rw [← he, Iso.inv_hom_id_assoc]
  exact
    { hom := baseChangeMap B e.hom he
      inv := baseChangeMap B e.inv heInv
      hom_inv_id := by
        rw [baseChangeMap_comp]
        simpa using baseChangeMap_id B fM
      inv_hom_id := by
        rw [baseChangeMap_comp]
        simpa using baseChangeMap_id B fN }

@[reassoc (attr := simp)]
theorem baseChangeIso_hom_proj
    {O O' : Type} [CommRing O] [CommRing O']
    (B : ArithmeticBaseMap O O')
    {M N : Scheme.{0}}
    {fM : M ⟶ ICMGeometry.baseScheme O}
    {fN : N ⟶ ICMGeometry.baseScheme O}
    (e : M ≅ N) (he : e.hom ≫ fN = fM) :
    (baseChangeIso B e he).hom ≫ baseChangeProj B fN =
      baseChangeProj B fM ≫ e.hom := by
  exact baseChangeMap_proj B e.hom he

@[reassoc (attr := simp)]
theorem baseChangeIso_hom_struct
    {O O' : Type} [CommRing O] [CommRing O']
    (B : ArithmeticBaseMap O O')
    {M N : Scheme.{0}}
    {fM : M ⟶ ICMGeometry.baseScheme O}
    {fN : N ⟶ ICMGeometry.baseScheme O}
    (e : M ≅ N) (he : e.hom ≫ fN = fM) :
    (baseChangeIso B e he).hom ≫ baseChangeStruct B fN =
      baseChangeStruct B fM := by
  exact baseChangeMap_struct B e.hom he

end ICMBaseChange

namespace CorrectedPreabelianTransferData

variable {B : ModelGeometryBoundary.{v} S}

/-- The actual generic Shimura morphism, viewed in the generic fibre of the
target-prime ambient integral model. -/
noncomputable def targetGenericToBaseChangeLift
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetGenericShimuraVariety.carrier ⟶
      ICMGeometry.genericFibre
        D.baseModelOverTargetPrime.structureMorphism :=
  ICMBaseChange.genericFibreLift
    (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom
    D.targetGenericShimuraVariety.structureMorphism
    (D.targetGenericToBaseChange_over D.targetGenericFunctoriality)

@[reassoc (attr := simp)]
theorem targetGenericToBaseChangeLift_proj
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetGenericToBaseChangeLift ≫
        ICMGeometry.genericFibreProj
          D.baseModelOverTargetPrime.structureMorphism =
      (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom :=
  ICMBaseChange.genericFibreLift_proj _ _ _

@[reassoc (attr := simp)]
theorem targetGenericToBaseChangeLift_struct
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetGenericToBaseChangeLift ≫
        ICMGeometry.genericFibreStruct
          D.baseModelOverTargetPrime.structureMorphism =
      D.targetGenericShimuraVariety.structureMorphism :=
  ICMBaseChange.genericFibreLift_struct _ _ _

end CorrectedPreabelianTransferData

/-- **The finite-adelic compatibility used after Va3 Lemma 6.2.3.**

The finite Shimura map `G₂ ⟶ G` induces a homomorphism on the actual
prime-to-`p` finite-adelic groups and an equivariant morphism of the actual
generic Shimura varieties.  Va3 then chooses the compact open subgroup
`𝒽₀` inside the kernel of this homomorphism.  These are precisely the
relations which make the component map constant on `𝒽₀`-orbits.

Canonical finite-adelic point groups and their Hecke actions are outside
pinned Mathlib, so this is a narrow actual-object-indexed Shimura
functoriality boundary.  It contains no quotient-to-model morphism, open
locus, normalization, extension property, or integral-canonical-model
conclusion. -/
structure Va3FiniteAdelicMapCompatibility
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (H : Va3TargetComponentStabilizerData D E C) where
  /-- The actual prime-to-`p` finite-adelic group on the ambient target of
  the finite Shimura map. -/
  baseAmbientGroup : Type v
  [baseAmbientGroupStructure : Group baseAmbientGroup]
  /-- The homomorphism `G₂(𝔸_f^p) ⟶ G(𝔸_f^p)` induced by the
  already represented finite Shimura map. -/
  finiteAdelicMap : H.ambientGroup →* baseAmbientGroup
  /-- The natural action on the generic fibre of `M_{O_(v₂)}`. -/
  baseGenericAction : FiniteLevel.HeckeAction baseAmbientGroup
    (ICMGeometry.genericFibreStruct
      D.baseModelOverTargetPrime.structureMorphism)
  /-- Equivariance of the actual generic Shimura morphism for the induced
  finite-adelic homomorphism. -/
  targetGeneric_equivariant : ∀ gamma : H.ambientGroup,
    (H.ambientGenericAction gamma).toHom ≫
        D.targetGenericToBaseChangeLift =
      D.targetGenericToBaseChangeLift ≫
        (baseGenericAction (finiteAdelicMap gamma)).toHom
  /-- The compact open subgroup used in Va3 3.3.2 acts trivially on the
  generic fibre of the ambient model through the finite-adelic homomorphism.

  Va3 6.2.3 phrases this as `𝒽₀` lying in the kernel of
  `G₂(𝔸_f^p) → G(𝔸_f^p)`; that is a sufficient but strictly stronger
  condition, and it is unsatisfiable for the actual modular ambient group
  `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`, whose map to `PGL₂(𝔸_f)` has central kernel
  containing no open subgroup.  Only the triviality of the induced *action* is
  ever used downstream, and it is what the actual datum satisfies: the image
  of `𝒽₀` lies in the level subgroup of `G(𝔸_f^p)` at which the ambient
  integral model is taken. -/
  compactOpen_actsTrivially : ∀ gamma : H.compactOpen.toSubgroup,
    baseGenericAction (finiteAdelicMap gamma.1.1) = 1

attribute [instance]
  Va3FiniteAdelicMapCompatibility.baseAmbientGroupStructure

namespace Va3FiniteAdelicMapCompatibility

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}
  {H : Va3TargetComponentStabilizerData D E C}

/-- The compact kernel acts trivially after the selected component is mapped
to the generic fibre of the ambient model. -/
theorem targetComponentMap_compact_invariant
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (gamma : H.compactOpen.toSubgroup) :
    (H.genericAction gamma.1).toHom ≫
        C.targetComponentOverBase.inclusion ≫
        D.targetGenericToBaseChangeLift =
      C.targetComponentOverBase.inclusion ≫
        D.targetGenericToBaseChangeLift := by
  rw [← Category.assoc, H.genericAction_ambient]
  simp only [Category.assoc]
  rw [P.targetGeneric_equivariant, P.compactOpen_actsTrivially gamma]
  simp

/-- The same compact-kernel invariance after composing with the actual
generic-to-model map used by relative normalization. -/
theorem targetComponentToAmbient_compact_invariant
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (gamma : H.compactOpen.toSubgroup) :
    (H.genericAction gamma.1).toHom ≫
        C.targetComponentOverBase.inclusion ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      C.targetComponentOverBase.inclusion ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom := by
  have h := congrArg (fun z => z ≫
      ICMGeometry.genericFibreProj
        D.baseModelOverTargetPrime.structureMorphism)
    (P.targetComponentMap_compact_invariant gamma)
  simpa only [Category.assoc,
    CorrectedPreabelianTransferData.targetGenericToBaseChangeLift_proj] using h

/-- The natural prime-to-`p` action on the generic fibre of the ambient model
extends uniquely to the actual ambient integral model. -/
noncomputable def baseIntegralAction
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    FiniteLevel.HeckeAction P.baseAmbientGroup
      D.baseModelOverTargetPrime.structureMorphism :=
  ICMGeometry.extendGenericAction
    D.targetGenericShimuraVariety.testClass
    D.baseModelOverTargetPrime.structureMorphism
    D.baseModelOverTargetPrime_smooth
    (D.baseModelOverTargetPrime_extensionProperty hrestrict hEP)
    P.baseGenericAction

/-- The integral ambient action has the prescribed generic Hecke action. -/
theorem baseIntegralAction_generic
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (gamma : P.baseAmbientGroup) :
    ICMGeometry.genericFibreMap
        (P.baseIntegralAction hrestrict hEP gamma).toHom
        (FiniteLevel.AutOver.toHom_over
          (P.baseIntegralAction hrestrict hEP gamma)) =
      (P.baseGenericAction gamma).toHom :=
  ICMGeometry.extendGenericAction_generic
    D.targetGenericShimuraVariety.testClass
    D.baseModelOverTargetPrime.structureMorphism
    D.baseModelOverTargetPrime_smooth
    (D.baseModelOverTargetPrime_extensionProperty hrestrict hEP)
    P.baseGenericAction gamma

/-- The actual generic Shimura morphism is equivariant for the ambient
prime-to-`p` Hecke action and its unique integral extension.  This is the
integral-model form of `targetGeneric_equivariant`, obtained by composing the
generic-fibre equation with the actual generic-fibre projection. -/
theorem targetGenericToBaseChange_integral_equivariant
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (gamma : H.ambientGroup) :
    (H.ambientGenericAction gamma).toHom ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom ≫
        (P.baseIntegralAction hrestrict hEP
          (P.finiteAdelicMap gamma)).toHom := by
  have h := congrArg (fun z => z ≫
      ICMGeometry.genericFibreProj
        D.baseModelOverTargetPrime.structureMorphism)
    (P.targetGeneric_equivariant gamma)
  rw [← P.baseIntegralAction_generic hrestrict hEP
    (P.finiteAdelicMap gamma)] at h
  simp only [Category.assoc, ICMGeometry.genericFibreMap_proj] at h
  rw [CorrectedPreabelianTransferData.targetGenericToBaseChangeLift_proj] at h
  rw [CorrectedPreabelianTransferData.targetGenericToBaseChangeLift_proj_assoc] at h
  exact h

end Va3FiniteAdelicMapCompatibility

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The normalization comparison is a morphism over the target localization. -/
theorem normalizationToDescendedComponent_structure
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.normalizationToDescendedComponent I A K ≫
        Q.descendedComponent.structureMorphism =
      (Q.descendedGenericComponentNormalizationData I A K).structureMorphism := by
  rw [← Q.descendedToAmbient_over I A K]
  rw [← Category.assoc,
    Q.normalizationToDescendedComponent_toAmbient I A K]
  rfl

/-- The normalization of the descended generic component is smooth because its
canonical comparison with the effectively descended smooth component is an
isomorphism over the target localization. -/
theorem descendedGenericComponentNormalization_smooth
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Smooth
      (Q.descendedGenericComponentNormalizationData I A K).structureMorphism := by
  let d := Q.normalizationToDescendedComponent I A K
  letI : IsIso d := Q.normalizationToDescendedComponent_isIso I A K
  letI : Smooth Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K)
  rw [← normalizationToDescendedComponent_structure I A K Q]
  infer_instance

/-- The normalization of the descended generic component inherits the
extension property from the effectively descended component. -/
theorem descendedGenericComponentNormalization_extensionProperty
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      (Q.descendedGenericComponentNormalizationData I A K).structureMorphism := by
  let d := Q.normalizationToDescendedComponent I A K
  letI : IsIso d := Q.normalizationToDescendedComponent_isIso I A K
  have hd := normalizationToDescendedComponent_structure I A K Q
  have hd_inv : inv d ≫
        (Q.descendedGenericComponentNormalizationData I A K).structureMorphism =
      Q.descendedComponent.structureMorphism := by
    rw [← hd]
    simp
  exact ICMGeometry.hasExtensionProperty_of_iso (asIso d).symm hd_inv
    (I.descendedComponent_extensionProperty A K Q)

/-- The finite-level component-induction base: one compact quotient for each
distinct ambient Hecke translate of the selected generic component. -/
noncomputable def componentInducedCompactQuotientModel
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    IntegralModelScheme D.targetPrime.localRing where
  carrier := ∐ fun _ : H.OrbitComponent => R.quotient.Q
  structureMorphism := Limits.Sigma.desc fun _ : H.OrbitComponent =>
    R.quotient.structMor

/-- Forget the Hecke-translate index on the coproduct of compact quotients. -/
noncomputable def compactQuotientFold
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    (∐ fun _ : H.OrbitComponent => R.quotient.Q) ⟶ R.quotient.Q :=
  Limits.Sigma.desc fun _ : H.OrbitComponent => 𝟙 R.quotient.Q

/-- The componentwise compact-quotient projection is the pullback of the
single projection `C_p ⟶ C_p/H₀` along the fold map. -/
noncomputable def componentInducedProjectionPullbackIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    (Q.componentInducedTargetModel I A K H).carrier ≅
      Limits.pullback (compactQuotientFold H R) R.quotient.proj :=
  Limits.Sigma.mapIso (fun _ : H.OrbitComponent =>
      ICMGeometry.pullbackIdLeftIso R.quotient.proj) ≪≫
    ICMGeometry.sigmaPullbackIso
      (fun _ : H.OrbitComponent => R.quotient.Q)
      (fun _ : H.OrbitComponent => 𝟙 R.quotient.Q)
      R.quotient.proj

/-- The coproduct of the compact-open quotient projections, presented through
the preceding pullback identification. -/
noncomputable def componentInducedCompactQuotientProjection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    (Q.componentInducedTargetModel I A K H).carrier ⟶
      (Q.componentInducedCompactQuotientModel I A K H R).carrier :=
  (Q.componentInducedProjectionPullbackIso I A K H R).hom ≫
    Limits.pullback.fst (compactQuotientFold H R) R.quotient.proj

@[reassoc (attr := simp)]
theorem sigma_ι_componentInducedCompactQuotientProjection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (U : H.OrbitComponent) :
    Limits.Sigma.ι
          (fun _ : H.OrbitComponent => Q.descendedComponent.carrier) U ≫
        Q.componentInducedCompactQuotientProjection I A K H R =
      R.quotient.proj ≫
        Limits.Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U := by
  simp [componentInducedCompactQuotientProjection,
    componentInducedProjectionPullbackIso]
  change (ICMGeometry.pullbackIdLeftIso R.quotient.proj).hom ≫
      Limits.Sigma.ι
          (fun _ : H.OrbitComponent =>
            Limits.pullback (𝟙 R.quotient.Q) R.quotient.proj) U ≫
        (ICMGeometry.sigmaPullbackIso
          (fun _ : H.OrbitComponent => R.quotient.Q)
          (fun _ : H.OrbitComponent => 𝟙 R.quotient.Q)
          R.quotient.proj).hom ≫
          Limits.pullback.fst
            (Limits.Sigma.desc
              (fun _ : H.OrbitComponent => 𝟙 R.quotient.Q))
            R.quotient.proj = _
  rw [ICMGeometry.sigmaPullbackIso_hom_fst]
  simp

/-- The component-induced quotient projection is a morphism over the target
reflex localization. -/
@[reassoc (attr := simp)]
theorem componentInducedCompactQuotientProjection_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    Q.componentInducedCompactQuotientProjection I A K H R ≫
        (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism =
      (Q.componentInducedTargetModel I A K H).structureMorphism := by
  apply Limits.Sigma.hom_ext
  intro U
  rw [sigma_ι_componentInducedCompactQuotientProjection_assoc]
  simp [componentInducedCompactQuotientModel,
    componentInducedTargetModel, R.projection_over]

/-- Smoothness of the compact quotient assembles over all Hecke translates. -/
theorem componentInducedCompactQuotientModel_smooth
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    Smooth
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism := by
  apply IsZariskiLocalAtSource.sigmaDesc
  intro U
  exact R.quotient_smooth

/-- Local finite type of the compact quotient likewise assembles over all
Hecke translates. -/
theorem componentInducedCompactQuotientModel_locallyOfFiniteType
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    LocallyOfFiniteType
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism := by
  apply IsZariskiLocalAtSource.sigmaDesc
  intro U
  exact R.quotient_locallyOfFiniteType

/-- **Global component induction preserves the compact-level pro-etale
cover.** The coproduct projection is a base change of the single compact-open
quotient projection, up to the explicit pullback isomorphism above. -/
theorem componentInducedCompactQuotientProjection_proEtale
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    ProEtale.IsVasiuProEtaleCover
      (Q.componentInducedCompactQuotientProjection I A K H R) := by
  have hpull : ProEtale.IsVasiuProEtaleCover
      (Limits.pullback.fst (compactQuotientFold H R) R.quotient.proj) :=
    ProEtale.IsVasiuProEtaleCover.of_isPullback
      (IsPullback.of_hasPullback
        (compactQuotientFold H R) R.quotient.proj).flip
      R.projection_proEtale
  exact ProEtale.isVasiuProEtaleCover_of_iso
    (Q.componentInducedProjectionPullbackIso I A K H R) hpull

end Va3EffectiveGaloisComponentDescent

namespace Va3FiniteGaloisBase.SourceExtensionData

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}

/-- Every target healthy-regular test scheme has dense generic fibre.  This
is not an additional source assumption: ascend to the finite Galois base,
use the density already carried there, and descend density through the
surjective scalar-extension projection. -/
theorem targetGenericFibre_dense (A : E.SourceExtensionData)
    {Y : Scheme.{0}}
    (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing)
    (hY : D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY) :
    DenseRange (ICMGeometry.genericFibreProj fY).base := by
  let fYE := ICMBaseChange.baseChangeStruct E.base fY
  let pY := ICMBaseChange.baseChangeProj E.base fY
  have hYE : A.testClass.IsHealthyRegular fYE :=
    A.targetHealthyBaseChange.ascend fY hY
  have hdenseE : DenseRange (ICMGeometry.genericFibreProj fYE).base :=
    A.genericFibre_dense fYE hYE
  have hpY : Function.Surjective pY.base :=
    (ICMBaseChange.surjective_baseChangeProj
      (B := E.base) (by infer_instance) fY).1
  have hdenseComp : DenseRange
      (pY.base ∘ (ICMGeometry.genericFibreProj fYE).base) :=
    hpY.denseRange.comp hdenseE pY.continuous
  let hpc := ICMBaseChange.baseChange_condition E.base fY
  let k := (ICMBaseChange.genericFibreOverBase E.base A.targetCartesian fYE).hom ≫
    ICMGeometry.genericFibreMap pY hpc
  have hk : k ≫ ICMGeometry.genericFibreProj fY =
      ICMGeometry.genericFibreProj fYE ≫ pY := by
    simp [k, fYE, pY]
  have hdenseComp' : DenseRange
      (ICMGeometry.genericFibreProj fYE ≫ pY).base := by
    simpa only [Scheme.Hom.comp_base] using hdenseComp
  rw [← hk] at hdenseComp'
  exact DenseRange.of_comp (by
    simpa only [Scheme.Hom.comp_base] using hdenseComp')

end Va3FiniteGaloisBase.SourceExtensionData

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- **Faithful flatness of Va3's selected integral component `C''_p`.**

Va3 defines an integral model to be faithfully flat in 3.2.3(1), and in the
reverse direction of Lemma 6.2.3 (line 4712) selects `C'_p` as the integral
open-and-closed component extending the chosen generic component, then pulls
it to `C''_p`.  Pinned Mathlib does not represent the prime-to-`p` Hecke
action whose component transitivity proves that this selected component
meets the special fibre.  This narrow source datum records only the resulting
surjectivity over the finite Galois DVR.  It contains no descent, target-model,
normalization, comparison, or open-immersion conclusion. -/
structure Va3SelectedSourceComponentFaithfulFlatness
    (I : Va3SourceIntegralComponent D E C) : Prop where
  /-- The selected integral component is faithfully flat over its DVR; its
  flatness is already derived from smoothness, so only surjectivity remains. -/
  surjective : Surjective
    (E.sourceComponentStructure I.sourceComponent)

/-- Faithful flatness passes from `C''_p` to the actual Mumford-descended
component `C_p`: the finite Galois base map is surjective and the descent
projection lies over it. -/
theorem descendedComponent_surjective
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (F : Va3SelectedSourceComponentFaithfulFlatness I) :
    Surjective Q.descendedComponent.structureMorphism := by
  haveI hsource : Surjective
      (E.sourceComponentStructure I.sourceComponent) := F.surjective
  haveI hbase : Surjective E.base.baseMap := by infer_instance
  haveI hcomp : Surjective
      (Q.projection ≫ Q.descendedComponent.structureMorphism) := by
    rw [Q.projection_over]
    change Surjective
      (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap)
    infer_instance
  exact Surjective.of_comp Q.projection Q.descendedComponent.structureMorphism

/-- One surjective component inclusion suffices to make the full Hecke-
induced target model surjective over the target reflex DVR. -/
theorem componentInducedTargetModel_surjective
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (F : Va3SelectedSourceComponentFaithfulFlatness I) :
    Surjective
      (Q.componentInducedTargetModel I A K H).structureMorphism := by
  let U : H.OrbitComponent :=
    ⟨Set.range C.targetComponentOverBase.inclusion.base,
      C.targetComponentOverBase, rfl⟩
  haveI hdesc : Surjective Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_surjective I A K F
  haveI hcomp : Surjective
      (Limits.Sigma.ι
          (fun _ : H.OrbitComponent => Q.descendedComponent.carrier) U ≫
        (Q.componentInducedTargetModel I A K H).structureMorphism) := by
    simpa [componentInducedTargetModel]
  exact Surjective.of_comp
    (Limits.Sigma.ι
      (fun _ : H.OrbitComponent => Q.descendedComponent.carrier) U)
    (Q.componentInducedTargetModel I A K H).structureMorphism

/-- **The component-induced target model has Va3's extension property.**

The Mumford-descended selected component already has EP.  The normal-flat
generic-clopen theorem extends the generic decomposition of a healthy test
scheme to its actual base, target generic-fibre density makes the component
factorization unique, and the preceding coproduct theorem assembles EP over
all Hecke translates. -/
theorem componentInducedTargetModel_extensionProperty
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      (Q.componentInducedTargetModel I A K H).structureMorphism := by
  simpa only [componentInducedTargetModel] using
    ICMGeometry.hasExtensionProperty_sigma_of_normalFlatGenericClopen
      N (fun fY hY => A.targetGenericFibre_dense fY hY)
      (fun _ : H.OrbitComponent => Q.descendedComponent.carrier)
      (fun _ : H.OrbitComponent => Q.descendedComponent.structureMorphism)
      (fun _ : H.OrbitComponent =>
        I.descendedComponent_extensionProperty A K Q)

/-- **The component-induced construction is an actual target integral
canonical model.**

This is the existence conclusion reached in the reverse direction of Va3
Lemma 6.2.3 before its final strict-henselian comparison.  Smoothness, the
full target generic-fibre identification, and EP were already proved; the
preceding faithful-flatness argument supplies the last defining clause. -/
theorem componentInducedTargetModel_isICM
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (F : Va3SelectedSourceComponentFaithfulFlatness I) :
    ICMGeometry.IsIntegralCanonicalModel
      D.targetGenericShimuraVariety.testClass
      (Q.componentInducedTargetModel I A K H).structureMorphism
      D.targetGenericShimuraVariety.structureMorphism
      (Q.componentInducedTargetGenericIso I A K H) where
  smooth := Q.componentInducedTargetModel_smooth I A K H
  surjective := Q.componentInducedTargetModel_surjective I A K H F
  genericIso_over := Q.componentInducedTargetGenericIso_over I A K H
  extensionProperty :=
    Q.componentInducedTargetModel_extensionProperty I A K H N

/-- **Va3 3.2.3.1(6): extension property descends through a pro-etale
cover.**

Vasiu states that `Y₁ ⟶ Y` pro-etale implies `Y₁` has EP iff `Y` has
EP.  **The descent half, which is what this structure asserts, is false in
general** (finding S1 of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`):
`𝓜 → 𝓜/K(3)^p` is a pro-etale cover, `𝓜` has EP, and the finite quotient does
not (`StandardModularLevelThreeNoExtensionProperty`).  So this structure is
uninhabited for real Shimura data, and so is every package that takes it as a
field.  Descent does hold once the cover is trivialized:
`ICMGeometry.hasExtensionProperty_of_section`
(`RequestProject.Conditional.ExtensionPropertySplitDescent`) proves it along any
split morphism.  Va3 6.2.3 needs EP only on `𝒞_p`, not on the finite quotient
`𝒞_p/𝒽₀`; with the corrected target (`ModelGeometryBoundary.IsFiniteLevelOfICM`)
this field is not needed. -/
structure Va3ProEtaleExtensionPropertyDescent
    (D : CorrectedPreabelianTransferData p hp S Lb B) : Prop where
  descends : ∀ {X Y : Scheme.{0}} (q : X ⟶ Y)
    (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
    ProEtale.IsVasiuProEtaleCover q →
      ICMGeometry.HasExtensionProperty
        D.targetGenericShimuraVariety.testClass (q ≫ fY) →
      ICMGeometry.HasExtensionProperty
        D.targetGenericShimuraVariety.testClass fY

/-- **The single instance of Va3 3.2.3.1(6) that the component step of
Va3 Lemma 6.2.3 actually consumes.**

The general descent statement above is applied exactly once, at the actual
compact-quotient projection `C_p ⟶ C_p/𝒽₀` of the field `R`.  Isolating that
instance keeps the hypothesis of Va3 6.2.3 as weak as the proof needs; the
general statement implies it (`Va3ProEtaleExtensionPropertyDescent.toCompactQuotient`),
and it is available unconditionally whenever the compact-quotient projection is
an isomorphism (`va3CompactQuotientExtensionPropertyDescent_of_isIso`), which is
what happens at every index where the chosen compact-open level acts trivially
on the descended component. -/
structure Va3CompactQuotientExtensionPropertyDescent
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) : Prop where
  /-- EP passes from `C_p` down to the compact quotient `C_p/𝒽₀`. -/
  descends :
    ICMGeometry.HasExtensionProperty
        D.targetGenericShimuraVariety.testClass
        (R.quotient.proj ≫ R.quotient.structMor) →
      ICMGeometry.HasExtensionProperty
        D.targetGenericShimuraVariety.testClass R.quotient.structMor

/-- The general pro-etale descent statement of Va3 3.2.3.1(6) gives the single
instance the component step consumes. -/
theorem Va3ProEtaleExtensionPropertyDescent.toCompactQuotient
    {I : Va3SourceIntegralComponent D E C} {A : E.SourceExtensionData}
    {K : I.BaseChangeCompatibility}
    {Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)}
    {H : Va3TargetComponentStabilizerData D E C}
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (T : Va3ProEtaleExtensionPropertyDescent D) :
    Va3CompactQuotientExtensionPropertyDescent I A K Q H R :=
  ⟨T.descends R.quotient.proj R.quotient.structMor R.projection_proEtale⟩

/-- **The instance of Va3 3.2.3.1(6) used by Va3 6.2.3 is unconditional when the
compact-quotient projection is an isomorphism.**  That is the case at every
index where the chosen compact open subgroup `𝒽₀` acts trivially on the
Mumford-descended component, so that `C_p` *is* its own quotient; the extension
property is then transported along the isomorphism by [Va3, 3.2.3.1 5′)]. -/
theorem va3CompactQuotientExtensionPropertyDescent_of_isIso
    {I : Va3SourceIntegralComponent D E C} {A : E.SourceExtensionData}
    {K : I.BaseChangeCompatibility}
    {Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)}
    {H : Va3TargetComponentStabilizerData D E C}
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    [IsIso R.quotient.proj] :
    Va3CompactQuotientExtensionPropertyDescent I A K Q H R :=
  ⟨fun h => ICMGeometry.hasExtensionProperty_of_iso (asIso R.quotient.proj) rfl h⟩

/-- The compact quotient inherits EP from `C_p` by Va3 3.2.3.1(6).  The
hypothesis `T` is the false descent half of that remark at a finite quotient
(finding S1); for real data it is only available when the projection splits
(`va3CompactQuotientExtensionPropertyDescent_of_isIso`,
`ICMGeometry.hasExtensionProperty_of_section`). -/
theorem compactQuotient_extensionProperty
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (T : Va3CompactQuotientExtensionPropertyDescent I A K Q H R) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass R.quotient.structMor := by
  apply T.descends
  rw [R.projection_over]
  exact I.descendedComponent_extensionProperty A K Q

/-- The compact quotient is surjective over the target DVR because its
pro-etale cover `C_p` is surjective over that DVR. -/
theorem compactQuotient_surjective
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (F : Va3SelectedSourceComponentFaithfulFlatness I) :
    Surjective R.quotient.structMor := by
  haveI hdesc : Surjective Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_surjective I A K F
  haveI hcomp : Surjective
      (R.quotient.proj ≫ R.quotient.structMor) := by
    rw [R.projection_over]
    infer_instance
  exact Surjective.of_comp R.quotient.proj R.quotient.structMor

/-- EP on the compact quotient assembles over all distinct Hecke translates
by the same generic-clopen argument used for the pro-level target model. -/
theorem componentInducedCompactQuotientModel_extensionProperty
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (T : Va3CompactQuotientExtensionPropertyDescent I A K Q H R) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism := by
  simpa only [componentInducedCompactQuotientModel] using
    ICMGeometry.hasExtensionProperty_sigma_of_normalFlatGenericClopen
      N (fun fY hY => A.targetGenericFibre_dense fY hY)
      (fun _ : H.OrbitComponent => R.quotient.Q)
      (fun _ : H.OrbitComponent => R.quotient.structMor)
      (fun _ : H.OrbitComponent =>
        Q.compactQuotient_extensionProperty I A K H R T)

/-- The full translated compact quotient is faithfully flat over the target
DVR; one represented Hecke component already maps surjectively. -/
theorem componentInducedCompactQuotientModel_surjective
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (F : Va3SelectedSourceComponentFaithfulFlatness I) :
    Surjective
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism := by
  let U : H.OrbitComponent :=
    ⟨Set.range C.targetComponentOverBase.inclusion.base,
      C.targetComponentOverBase, rfl⟩
  haveI hquot : Surjective R.quotient.structMor :=
    Q.compactQuotient_surjective I A K H R F
  haveI hcomp : Surjective
      (Limits.Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
        (Q.componentInducedCompactQuotientModel
          I A K H R).structureMorphism) := by
    simpa [componentInducedCompactQuotientModel]
  exact Surjective.of_comp
    (Limits.Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U)
    (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism

/-- **The translated compact quotient is an actual integral canonical
model.**

This is the finite compact level at which Va3 Remark 3.2.15 applies.  The
generic object is written as the model's actual generic fibre; the subsequent
Va3 3.2.14 embedding identifies it with the relevant open-and-closed generic
subscheme of the ambient model. -/
theorem componentInducedCompactQuotientModel_isICM
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (F : Va3SelectedSourceComponentFaithfulFlatness I)
    (T : Va3CompactQuotientExtensionPropertyDescent I A K Q H R) :
    ICMGeometry.IsIntegralCanonicalModel
      D.targetGenericShimuraVariety.testClass
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism
      (ICMGeometry.genericFibreStruct
        (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism)
      (Iso.refl _) where
  smooth := Q.componentInducedCompactQuotientModel_smooth I A K H R
  surjective :=
    Q.componentInducedCompactQuotientModel_surjective I A K H R F
  genericIso_over := by simp
  extensionProperty :=
    Q.componentInducedCompactQuotientModel_extensionProperty I A K H R N T

/-- **The ambient target-prime base change is an actual integral canonical
model for the target healthy-regular test class.**

The generic object is its displayed generic fibre.  Smoothness and
surjectivity are base-change consequences of the original base ICM, while EP
is the already proved restriction argument.  This packages the second ICM
hypothesis needed by Va3 Remark 3.2.15 without adding source data. -/
theorem ambientModel_isICM
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    ICMGeometry.IsIntegralCanonicalModel
      D.targetGenericShimuraVariety.testClass
      D.baseModelOverTargetPrime.structureMorphism
      (ICMGeometry.genericFibreStruct
        D.baseModelOverTargetPrime.structureMorphism)
      (Iso.refl _) where
  smooth := D.baseModelOverTargetPrime_smooth
  surjective := D.baseModelOverTargetPrime_surjective
  genericIso_over := by simp
  extensionProperty := D.baseModelOverTargetPrime_extensionProperty hrestrict hEP

/-! ### Compact-kernel descent to the ambient integral model -/

/-- On the generic fibre of the descended component, the integral action of
the chosen compact kernel does not change the map to the ambient model. -/
theorem genericFibreProj_descendedCompactAction_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (gamma : H.compactOpen.toSubgroup) :
    ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        (Q.descendedStabilizerAction I A K H gamma.1).toHom ≫
        Q.descendedToAmbient I A K =
      ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        Q.descendedToAmbient I A K := by
  rw [← Category.assoc]
  rw [← ICMGeometry.genericFibreMap_proj
    (Q.descendedStabilizerAction I A K H gamma.1).toHom
    (FiniteLevel.AutOver.toHom_over
      (Q.descendedStabilizerAction I A K H gamma.1))]
  rw [Q.descendedStabilizerAction_generic I A K H gamma.1]
  rw [Q.descendedGenericStabilizerAction_toHom I A K H gamma.1]
  have hInv :
      (Q.descendedTargetGenericComparison I A K).inv ≫
          ICMGeometry.genericFibreProj
            Q.descendedComponent.structureMorphism ≫
          Q.descendedToAmbient I A K =
        C.targetComponentOverBase.inclusion ≫
          (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom := by
    have h := congrArg
      (fun z => (Q.descendedTargetGenericComparison I A K).inv ≫ z)
      (Q.descendedTargetGenericComparison_toAmbient I A K)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.symm
  simp only [Category.assoc]
  rw [hInv, P.targetComponentToAmbient_compact_invariant gamma]
  exact Q.descendedTargetGenericComparison_toAmbient I A K

/-- EP uniqueness promotes the compact-kernel invariance from the generic
fibre to the actual Mumford-descended component. -/
theorem descendedToAmbient_compact_invariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (gamma : H.compactOpen.toSubgroup) :
    (Q.descendedStabilizerAction I A K H gamma.1).toHom ≫
        Q.descendedToAmbient I A K =
      Q.descendedToAmbient I A K := by
  let a := (Q.descendedStabilizerAction I A K H gamma.1).toHom
  have haOver : (a ≫ Q.descendedToAmbient I A K) ≫
        D.baseModelOverTargetPrime.structureMorphism =
      Q.descendedComponent.structureMorphism := by
    rw [Category.assoc, Q.descendedToAmbient_over I A K]
    exact FiniteLevel.AutOver.toHom_over
      (Q.descendedStabilizerAction I A K H gamma.1)
  apply (D.baseModelOverTargetPrime_extensionProperty hrestrict hEP).hom_ext
    (D.targetGenericShimuraVariety.testClass.healthy_of_smooth
      Q.descendedComponent.structureMorphism
      (Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K)))
    haOver (Q.descendedToAmbient_over I A K)
  apply ICMGeometry.genericFibre_hom_ext
  · simp only [ICMGeometry.genericFibreMap_proj]
    exact Q.genericFibreProj_descendedCompactAction_toAmbient I A K H P gamma
  · simp only [ICMGeometry.genericFibreMap_struct]

/-- The actual map from the compact-open quotient of `C_p` to the ambient
target-prime integral model, constructed from the quotient universal
property. -/
noncomputable def compactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    R.quotient.Q ⟶ D.baseModelOverTargetPrime.carrier :=
  R.quotient.isQuotient.desc (Q.descendedToAmbient I A K) (by
    intro gamma hgamma
    exact Q.descendedToAmbient_compact_invariant I A K H P hrestrict hEP
      ⟨gamma, hgamma⟩)

/-- Pulling the quotient-to-ambient map back along the quotient projection
recovers the actual descended component morphism. -/
@[reassoc (attr := simp)]
theorem projection_compactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    R.quotient.proj ≫
        Q.compactQuotientToAmbient I A K H R P hrestrict hEP =
      Q.descendedToAmbient I A K :=
  R.quotient.isQuotient.proj_desc _ _

/-- The integral morphism attached to one ambient Hecke translate of the
selected component.  The target action is the unique EP extension of the
actual generic Hecke action. -/
noncomputable def translatedDescendedToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (U : H.OrbitComponent) :
    Q.descendedComponent.carrier ⟶
      D.baseModelOverTargetPrime.carrier :=
  Q.descendedToAmbient I A K ≫
    (P.baseIntegralAction hrestrict hEP
      (P.finiteAdelicMap
        (Va3TargetComponentStabilizerData.translatingElement H U))).toHom

/-- The compact kernel also fixes every translated component morphism. -/
theorem translatedDescendedToAmbient_compact_invariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (U : H.OrbitComponent) (gamma : H.compactOpen.toSubgroup) :
    (Q.descendedStabilizerAction I A K H gamma.1).toHom ≫
        Q.translatedDescendedToAmbient I A K H P hrestrict hEP U =
      Q.translatedDescendedToAmbient I A K H P hrestrict hEP U := by
  simp only [translatedDescendedToAmbient, ← Category.assoc]
  rw [Q.descendedToAmbient_compact_invariant I A K H P hrestrict hEP gamma]

/-- One translated compact quotient maps to the ambient integral model by
the actual categorical quotient universal property. -/
noncomputable def translatedCompactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (U : H.OrbitComponent) :
    R.quotient.Q ⟶ D.baseModelOverTargetPrime.carrier :=
  R.quotient.isQuotient.desc
    (Q.translatedDescendedToAmbient I A K H P hrestrict hEP U) (by
      intro gamma hgamma
      exact Q.translatedDescendedToAmbient_compact_invariant
        I A K H P hrestrict hEP U ⟨gamma, hgamma⟩)

@[reassoc (attr := simp)]
theorem projection_translatedCompactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (U : H.OrbitComponent) :
    R.quotient.proj ≫
        Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U =
      Q.translatedDescendedToAmbient I A K H P hrestrict hEP U :=
  R.quotient.isQuotient.proj_desc _ _

/-- The actual component-induced morphism to the target-prime ambient model,
assembled from all finite-adelic translates. -/
noncomputable def componentInducedToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    (Q.componentInducedTargetModel I A K H).carrier ⟶
      D.baseModelOverTargetPrime.carrier :=
  Limits.Sigma.desc fun U : H.OrbitComponent =>
    Q.translatedDescendedToAmbient I A K H P hrestrict hEP U

/-- **The component-induced integral morphism has the canonical target
Shimura morphism as its generic fibre.**

After the explicit coproduct/base-change identification, this is checked on
each Hecke translate.  The selected-component equality is
`descendedTargetGenericComparison_toAmbient`; the translation is transported
by the actual generic/integral Hecke equivariance proved above.  Thus no
open-immersion or normalization conclusion is assumed. -/
theorem componentInducedTargetGenericIso_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    (Q.componentInducedTargetGenericIso I A K H).hom ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      ICMGeometry.genericFibreProj
          (Q.componentInducedTargetModel I A K H).structureMorphism ≫
        Q.componentInducedToAmbient I A K H P hrestrict hEP := by
  apply (cancel_epi (ICMGeometry.sigmaPullbackIso
    (fun _ : H.OrbitComponent => Q.descendedComponent.carrier)
    (fun _ : H.OrbitComponent => Q.descendedComponent.structureMorphism)
    (ICMGeometry.genericInclusion D.targetPrime.localRing)).hom).mp
  apply Limits.Sigma.hom_ext
  intro U
  simp only [componentInducedTargetGenericIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  simp only [componentInducedTargetModel, ICMGeometry.genericFibreProj]
  rw [ICMGeometry.sigmaPullbackIso_hom_fst_assoc]
  rw [Limits.Sigma.ι_desc_assoc]
  change
    Limits.Sigma.ι
          (fun _ : H.OrbitComponent => ICMGeometry.genericFibre
            Q.descendedComponent.structureMorphism) U ≫
        Limits.Sigma.map (fun _ : H.OrbitComponent =>
          (Q.descendedTargetGenericComparison I A K).hom) ≫
        Va3TargetComponentStabilizerData.componentInductionMap H ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        Limits.Sigma.ι
          (fun _ : H.OrbitComponent => Q.descendedComponent.carrier) U ≫
        Limits.Sigma.desc (fun U : H.OrbitComponent =>
          Q.translatedDescendedToAmbient I A K H P hrestrict hEP U)
  rw [Limits.Sigma.ι_map_assoc]
  simp only [Va3TargetComponentStabilizerData.componentInductionMap,
    Limits.Sigma.ι_desc_assoc]
  rw [Limits.Sigma.ι_desc]
  simp only [Va3TargetComponentStabilizerData.orbitMap, Category.assoc]
  rw [P.targetGenericToBaseChange_integral_equivariant hrestrict hEP]
  have h := congrArg (fun z => z ≫
      (P.baseIntegralAction hrestrict hEP
        (P.finiteAdelicMap
          (Va3TargetComponentStabilizerData.translatingElement H U))).toHom)
    (Q.descendedTargetGenericComparison_toAmbient I A K)
  simpa only [Category.assoc, translatedDescendedToAmbient] using h

/-- The coproduct of the translated compact quotients maps to the actual
ambient model.  No open-immersion assertion is built into this map. -/
noncomputable def componentInducedCompactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    (Q.componentInducedCompactQuotientModel I A K H R).carrier ⟶
      D.baseModelOverTargetPrime.carrier :=
  Limits.Sigma.desc fun U : H.OrbitComponent =>
    Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U

/-- **The global Va3 3.3.2 quotient factorization.**  The already constructed
component-induced pro-etale projection followed by the quotient-to-ambient
map is exactly the assembled integral finite-Shimura morphism. -/
theorem componentInducedCompactQuotient_factorization
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    Q.componentInducedCompactQuotientProjection I A K H R ≫
        Q.componentInducedCompactQuotientToAmbient
          I A K H R P hrestrict hEP =
      Q.componentInducedToAmbient I A K H P hrestrict hEP := by
  apply Limits.Sigma.hom_ext
  intro U
  rw [Q.sigma_ι_componentInducedCompactQuotientProjection_assoc I A K H R U]
  simp [componentInducedCompactQuotientToAmbient,
    componentInducedToAmbient]

/-! ### Strict-henselian component comparison and the ambient open locus

The last sentence of Va3 Lemma 6.2.3 compares the connected components after
base change to the common strict henselization.  For the compact quotient
constructed above, the comparison is applied to the actual quotient-to-
ambient morphism.  The only external source input below is the family of
genuine component isomorphisms along that actual morphism.  Open immersion is
then derived from those component isomorphisms and fpqc descent; it is not a
field of the comparison carrier. -/

/-- Every translated compact quotient map is over the target reflex-prime
base.  This follows from the quotient universal property and the fact that
the ambient Hecke action is an automorphism over that base. -/
theorem translatedCompactQuotientToAmbient_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (U : H.OrbitComponent) :
    Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U ≫
        D.baseModelOverTargetPrime.structureMorphism =
      R.quotient.structMor := by
  apply R.quotient.isQuotient.hom_ext
  rw [Q.projection_translatedCompactQuotientToAmbient_assoc
      I A K H R P hrestrict hEP U,
    R.projection_over]
  simp [translatedDescendedToAmbient, Q.descendedToAmbient_over I A K]

/-- The assembled compact-quotient morphism is an actual morphism over
`Spec O_(v₂)`. -/
theorem componentInducedCompactQuotientToAmbient_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP ≫
        D.baseModelOverTargetPrime.structureMorphism =
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism := by
  apply Limits.Sigma.hom_ext
  intro U
  simp only [componentInducedCompactQuotientToAmbient,
    componentInducedCompactQuotientModel,
    Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc]
  exact Q.translatedCompactQuotientToAmbient_over
    I A K H R P hrestrict hEP U

/-- **Va3 3.2.14 at the constructed compact level.**

After quotienting by the effective compact kernel, the generic finite-Shimura
map is an open-and-closed immersion into the ambient generic Shimura variety.
This is the exact generic assertion used before the integral
strict-henselian component argument.  Va3 Remark 3.2.14 proves the closed
embedding by the `Z_(p)` variant of Deligne `[De1, 1.15]`; equality of the
derived groups makes its image a union of connected components.  The datum is
indexed by the already constructed categorical quotient and its already
constructed ambient morphism.

This source boundary contains no integral component isomorphism, no
strict-henselian comparison, no ambient open immersion, no normalization or
integral-canonical-model conclusion. -/
structure Va3CompactLevelGenericClosedEmbedding
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) where
  /-- The effective-kernel quotient is generically an open immersion. -/
  generic_isOpenImmersion : IsOpenImmersion
    (ICMGeometry.genericFibreMap
      (Q.componentInducedCompactQuotientToAmbient
        I A K H R P hrestrict hEP)
      (Q.componentInducedCompactQuotientToAmbient_over
        I A K H R P hrestrict hEP))
  /-- The same generic map is a closed immersion, as in Va3 3.2.14. -/
  generic_isClosedImmersion : IsClosedImmersion
    (ICMGeometry.genericFibreMap
      (Q.componentInducedCompactQuotientToAmbient
        I A K H R P hrestrict hEP)
      (Q.componentInducedCompactQuotientToAmbient_over
        I A K H R P hrestrict hEP))

/-- **Va3 Remark 3.2.15 at the constructed compact level.**

This is the source's generic-to-integral continuation theorem, now indexed by
the actual map and by both actual ICM witnesses.  Unlike an earlier circular
use of Remark 3.2.15, the source and ambient ICMs are explicit prerequisites:
they are proved above from faithful flatness, smoothness, generic-fibre
identification, EP, and pro-etale EP descent.  The generic open-and-closed
map is likewise the exact Va3 3.2.14 boundary above.  The condition `p ≠ 2`
is retained literally from Remark 3.2.15.

The conclusion is only that this already constructed compact-level morphism
is open and closed.  It contains no strict-henselian component family,
normalization, target-normalization comparison, or final transfer/ICM
conclusion. -/
structure Va3Remark3215CompactLevelOpenClosed
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (G : Va3CompactLevelGenericClosedEmbedding
      I A K Q H R P hrestrict hEP)
    (hcompact : ICMGeometry.IsIntegralCanonicalModel
      D.targetGenericShimuraVariety.testClass
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism
      (ICMGeometry.genericFibreStruct
        (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism)
      (Iso.refl _))
    (hambient : ICMGeometry.IsIntegralCanonicalModel
      D.targetGenericShimuraVariety.testClass
      D.baseModelOverTargetPrime.structureMorphism
      (ICMGeometry.genericFibreStruct
        D.baseModelOverTargetPrime.structureMorphism)
      (Iso.refl _))
    (hp2 : p ≠ 2) : Prop where
  /-- Va3 3.2.15's open immersion on the actual compact quotient. -/
  integral_isOpenImmersion : IsOpenImmersion
    (Q.componentInducedCompactQuotientToAmbient
      I A K H R P hrestrict hEP)
  /-- The same morphism has open-and-closed image. -/
  integral_isClosedImmersion : IsClosedImmersion
    (Q.componentInducedCompactQuotientToAmbient
      I A K H R P hrestrict hEP)

/-! ### The selected Galois component over the common strict henselization

Va3 extends the selected finite-Galois component `C''_p` to the common
strict henselization.  The constructions below transport the actual
Mumford comparison through the chosen local factor and pullback pasting. -/

/-- The selected source component after scalar extension from the finite
Galois ring to the common strict henselization. -/
noncomputable def sourceComponentOverStrict
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    IntegralModelScheme Sh.carrier where
  carrier := ICMBaseChange.baseChangeModel F.toStrict
    (E.sourceComponentStructure I.sourceComponent)
  structureMorphism := ICMBaseChange.baseChangeStruct F.toStrict
    (E.sourceComponentStructure I.sourceComponent)

/-- The scalar-extended selected component includes into the direct strict-
henselian base change of the full source model. -/
noncomputable def sourceComponentOverStrictToSourceModel
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (sourceComponentOverStrict I Sh F).carrier ⟶ Sh.sourceModel.carrier :=
  ICMBaseChange.baseChangeMap F.toStrict I.sourceComponent.inclusion (by rfl) ≫
    F.sourceModelIso.hom

@[reassoc (attr := simp)]
theorem sourceComponentOverStrictToSourceModel_over
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    sourceComponentOverStrictToSourceModel I Sh F ≫
        Sh.sourceModel.structureMorphism =
      (sourceComponentOverStrict I Sh F).structureMorphism := by
  rw [sourceComponentOverStrictToSourceModel, Category.assoc,
    F.sourceModelIso_hom_struct]
  exact ICMBaseChange.baseChangeMap_struct F.toStrict
    I.sourceComponent.inclusion (by rfl)

instance sourceComponentOverStrictToSourceModel_isOpenImmersion
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    IsOpenImmersion (sourceComponentOverStrictToSourceModel I Sh F) := by
  let j := ICMBaseChange.baseChangeMap F.toStrict
    (fM := E.sourceComponentStructure I.sourceComponent)
    (fN := E.sourceModel.structureMorphism)
    I.sourceComponent.inclusion (by rfl)
  letI : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (ICMBaseChange.isPullback_baseChangeMap F.toStrict
        (fM := E.sourceComponentStructure I.sourceComponent)
        (fN := E.sourceModel.structureMorphism)
        I.sourceComponent.inclusion (by rfl)) inferInstance
  change IsOpenImmersion (j ≫ F.sourceModelIso.hom)
  infer_instance

instance sourceComponentOverStrictToSourceModel_isClosedImmersion
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    IsClosedImmersion (sourceComponentOverStrictToSourceModel I Sh F) := by
  let j := ICMBaseChange.baseChangeMap F.toStrict
    (fM := E.sourceComponentStructure I.sourceComponent)
    (fN := E.sourceModel.structureMorphism)
    I.sourceComponent.inclusion (by rfl)
  letI : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (ICMBaseChange.isPullback_baseChangeMap F.toStrict
        (fM := E.sourceComponentStructure I.sourceComponent)
        (fN := E.sourceModel.structureMorphism)
        I.sourceComponent.inclusion (by rfl)) inferInstance
  change IsClosedImmersion (j ≫ F.sourceModelIso.hom)
  infer_instance

/-- The selected finite-Galois source component remains locally Noetherian
after passage to the common strict henselization. -/
theorem sourceComponentOverStrict_isLocallyNoetherian
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    IsLocallyNoetherian (sourceComponentOverStrict I Sh F).carrier := by
  letI : Smooth (sourceComponentOverStrict I Sh F).structureMorphism :=
    ICMBaseChange.baseChange_smooth F.toStrict
      (E.sourceComponentStructure I.sourceComponent)
      (E.sourceComponent_smooth I.sourceComponent)
  exact LocallyOfFiniteType.isLocallyNoetherian
    (sourceComponentOverStrict I Sh F).structureMorphism

/-- The selected strict-base-changed source component is locally connected. -/
theorem sourceComponentOverStrict_locallyConnectedSpace
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    LocallyConnectedSpace (sourceComponentOverStrict I Sh F).carrier := by
  letI : IsLocallyNoetherian (sourceComponentOverStrict I Sh F).carrier :=
    sourceComponentOverStrict_isLocallyNoetherian I Sh F
  exact ICMGeometry.isLocallyNoetherian_locallyConnectedSpace _

/-- The actual represented family of connected components after strict base
change of the selected source component. -/
noncomputable def sourceComponentOverStrictComponents
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh)
    (c : _root_.ConnectedComponents
      (sourceComponentOverStrict I Sh F).carrier) :
    SchemeConnectedComponent (sourceComponentOverStrict I Sh F).carrier := by
  letI : LocallyConnectedSpace (sourceComponentOverStrict I Sh F).carrier :=
    sourceComponentOverStrict_locallyConnectedSpace I Sh F
  exact ICMGeometry.representedConnectedComponents _ c

/-- The actual represented strict-source components cover the scalar-extended
selected component. -/
theorem sourceComponentOverStrictComponents_cover
    (I : Va3SourceIntegralComponent D E C)
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (⋃ c, Set.range
      (sourceComponentOverStrictComponents I Sh F c).inclusion.base) =
        Set.univ := by
  letI : LocallyConnectedSpace (sourceComponentOverStrict I Sh F).carrier :=
    sourceComponentOverStrict_locallyConnectedSpace I Sh F
  exact ICMGeometry.representedConnectedComponents_cover _

section StrictGaloisComponent

variable (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
  (K : I.BaseChangeCompatibility)

/-- Direct base change of the Mumford-descended component to the common
strict henselization. -/
noncomputable def descendedComponentOverStrict
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D) :
    IntegralModelScheme Sh.carrier where
  carrier := ICMBaseChange.baseChangeModel Sh.targetBase
    Q.descendedComponent.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct Sh.targetBase
    Q.descendedComponent.structureMorphism

/-- The same component base changed first to the finite Galois ring and then
through its chosen factor in the strict henselization. -/
noncomputable def descendedComponentIteratedOverStrict
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    IntegralModelScheme Sh.carrier where
  carrier := ICMBaseChange.baseChangeModel F.toStrict
    (ICMBaseChange.baseChangeStruct E.base
      Q.descendedComponent.structureMorphism)
  structureMorphism := ICMBaseChange.baseChangeStruct F.toStrict
    (ICMBaseChange.baseChangeStruct E.base
      Q.descendedComponent.structureMorphism)

/-- Pullback pasting identifies iterated base change through the finite
Galois factor with direct base change to the strict henselization. -/
noncomputable def descendedComponentPastingIso
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (descendedComponentIteratedOverStrict I A K Q Sh F).carrier ≅
      (descendedComponentOverStrict I A K Q Sh).carrier := by
  have hIter : IsPullback
      (ICMBaseChange.baseChangeProj F.toStrict
          (ICMBaseChange.baseChangeStruct E.base
            Q.descendedComponent.structureMorphism) ≫
        ICMBaseChange.baseChangeProj E.base
          Q.descendedComponent.structureMorphism)
      ((descendedComponentIteratedOverStrict I A K Q Sh F).structureMorphism)
      Q.descendedComponent.structureMorphism Sh.targetBase.baseMap := by
    rw [← F.base_triangle]
    exact (IsPullback.of_hasPullback
      (ICMBaseChange.baseChangeStruct E.base
        Q.descendedComponent.structureMorphism) F.toStrict.baseMap).paste_horiz
        (IsPullback.of_hasPullback
          Q.descendedComponent.structureMorphism E.base.baseMap)
  exact hIter.isoIsPullback _ _
    (IsPullback.of_hasPullback
      Q.descendedComponent.structureMorphism Sh.targetBase.baseMap)

@[reassoc (attr := simp)]
theorem descendedComponentPastingIso_hom_proj
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (descendedComponentPastingIso I A K Q Sh F).hom ≫
        ICMBaseChange.baseChangeProj Sh.targetBase
          Q.descendedComponent.structureMorphism =
      ICMBaseChange.baseChangeProj F.toStrict
          (ICMBaseChange.baseChangeStruct E.base
            Q.descendedComponent.structureMorphism) ≫
        ICMBaseChange.baseChangeProj E.base
          Q.descendedComponent.structureMorphism := by
  exact IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
theorem descendedComponentPastingIso_hom_struct
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (descendedComponentPastingIso I A K Q Sh F).hom ≫
        (descendedComponentOverStrict I A K Q Sh).structureMorphism =
      (descendedComponentIteratedOverStrict I A K Q Sh F).structureMorphism := by
  exact IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- Mumford's finite-Galois base-change comparison transported through the
chosen factor to the common strict henselization. -/
noncomputable def baseChangeIsoOverStrict
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (descendedComponentIteratedOverStrict I A K Q Sh F).carrier ≅
      (sourceComponentOverStrict I Sh F).carrier :=
  ICMBaseChange.baseChangeIso F.toStrict Q.baseChangeIso (by
    exact Q.baseChangeIso_commutes)

/-- The actual strict-henselian comparison obtained by composing pullback
pasting with the scalar extension of Mumford's comparison. -/
noncomputable def descendedComponentOverStrictIsoSourceComponent
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (descendedComponentOverStrict I A K Q Sh).carrier ≅
      (sourceComponentOverStrict I Sh F).carrier :=
  (descendedComponentPastingIso I A K Q Sh F).symm ≪≫
    baseChangeIsoOverStrict I A K Q Sh F

/-- The strict-henselian comparison is over the common strict base, not just
an abstract isomorphism of total schemes. -/
@[reassoc (attr := simp)]
theorem descendedComponentOverStrictIsoSourceComponent_over
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (descendedComponentOverStrictIsoSourceComponent I A K Q Sh F).hom ≫
        (sourceComponentOverStrict I Sh F).structureMorphism =
      (descendedComponentOverStrict I A K Q Sh).structureMorphism := by
  apply (cancel_epi
    (descendedComponentPastingIso I A K Q Sh F).hom).mp
  simp only [descendedComponentOverStrictIsoSourceComponent, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [descendedComponentPastingIso_hom_struct]
  simpa only [baseChangeIsoOverStrict, sourceComponentOverStrict,
    descendedComponentIteratedOverStrict] using
    (ICMBaseChange.baseChangeIso_hom_struct F.toStrict Q.baseChangeIso (by
      exact Q.baseChangeIso_commutes))

/-- On the old schemes, the strict comparison recovers the actual quotient
projection from the selected source component to its descent. -/
@[reassoc (attr := simp)]
theorem descendedComponentOverStrictIsoSourceComponent_projection
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (descendedComponentOverStrictIsoSourceComponent I A K Q Sh F).hom ≫
        ICMBaseChange.baseChangeProj F.toStrict
          (E.sourceComponentStructure I.sourceComponent) ≫ Q.projection =
      ICMBaseChange.baseChangeProj Sh.targetBase
        Q.descendedComponent.structureMorphism := by
  apply (cancel_epi
    (descendedComponentPastingIso I A K Q Sh F).hom).mp
  simp [descendedComponentOverStrictIsoSourceComponent,
    baseChangeIsoOverStrict, Q.baseChangeIso_projection]

/-- The actual connected-component family transported from the selected
source component to Mumford's descended component over the strict base. -/
noncomputable def descendedComponentOverStrictComponents
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh)
    (c : _root_.ConnectedComponents
      (sourceComponentOverStrict I Sh F).carrier) :
    SchemeConnectedComponent
      (descendedComponentOverStrict I A K Q Sh).carrier :=
  ICMGeometry.SchemeConnectedComponent.mapIso
    (sourceComponentOverStrictComponents I Sh F c)
    (descendedComponentOverStrictIsoSourceComponent I A K Q Sh F).symm

/-- The transported represented components cover the strict base change of
Mumford's descended component. -/
theorem descendedComponentOverStrictComponents_cover
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (Sh : Va3CommonStrictHenselization D)
    (F : E.StrictHenselizationFactorization Sh) :
    (⋃ c, Set.range
      (descendedComponentOverStrictComponents I A K Q Sh F c).inclusion.base) =
        Set.univ := by
  exact ICMGeometry.SchemeConnectedComponent.mapIso_cover
    (sourceComponentOverStrictComponents I Sh F)
    (descendedComponentOverStrictIsoSourceComponent I A K Q Sh F).symm
    (sourceComponentOverStrictComponents_cover I Sh F)

end StrictGaloisComponent

/-! ### Actual strict-base components at compact level

The compact quotient and the ambient base model are smooth over the target
reflex ring.  After passage to the Noetherian common strict henselization,
both are therefore locally Noetherian and locally connected.  Their genuine
topological connected components are consequently represented by actual
open-and-closed subschemes.  This constructs the two component families
which Va3 Remark 3.2.15 compares; it does not assume a comparison between
them. -/

/-- The actual compact-level component-induced model after passage to the
common strict henselization. -/
noncomputable def compactQuotientModelOverStrict
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (Sh : Va3CommonStrictHenselization D) :
    IntegralModelScheme Sh.carrier where
  carrier := ICMBaseChange.baseChangeModel Sh.targetBase
    (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct Sh.targetBase
    (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism

/-- Smoothness over the Noetherian strict base makes the compact-level model
locally Noetherian. -/
theorem compactQuotientModelOverStrict_isLocallyNoetherian
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (Sh : Va3CommonStrictHenselization D) :
    IsLocallyNoetherian
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier := by
  letI : Smooth
      (compactQuotientModelOverStrict I A K Q H R Sh).structureMorphism :=
    ICMBaseChange.baseChange_smooth Sh.targetBase
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism
      (Q.componentInducedCompactQuotientModel_smooth I A K H R)
  exact LocallyOfFiniteType.isLocallyNoetherian
    (compactQuotientModelOverStrict I A K Q H R Sh).structureMorphism

/-- The strict compact-level model is locally connected. -/
theorem compactQuotientModelOverStrict_locallyConnectedSpace
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (Sh : Va3CommonStrictHenselization D) :
    LocallyConnectedSpace
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier := by
  letI : IsLocallyNoetherian
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier :=
    compactQuotientModelOverStrict_isLocallyNoetherian I A K Q H R Sh
  exact ICMGeometry.isLocallyNoetherian_locallyConnectedSpace _

/-- The actual represented connected components of the compact-level model
over the common strict base. -/
noncomputable def compactQuotientModelOverStrictComponents
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (Sh : Va3CommonStrictHenselization D)
    (c : _root_.ConnectedComponents
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier) :
    SchemeConnectedComponent
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier := by
  letI : LocallyConnectedSpace
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier :=
    compactQuotientModelOverStrict_locallyConnectedSpace I A K Q H R Sh
  exact ICMGeometry.representedConnectedComponents _ c

/-- The represented compact-level components cover the entire strict-base
change. -/
theorem compactQuotientModelOverStrictComponents_cover
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (Sh : Va3CommonStrictHenselization D) :
    (⋃ c, Set.range
      (compactQuotientModelOverStrictComponents I A K Q H R Sh c).inclusion.base) =
        Set.univ := by
  letI : LocallyConnectedSpace
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier :=
    compactQuotientModelOverStrict_locallyConnectedSpace I A K Q H R Sh
  exact ICMGeometry.representedConnectedComponents_cover _

/-- Distinct represented compact-level components have disjoint ranges. -/
theorem compactQuotientModelOverStrictComponents_pairwise
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (Sh : Va3CommonStrictHenselization D) :
    Pairwise fun c d : _root_.ConnectedComponents
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier =>
      Disjoint
        (Set.range
          (compactQuotientModelOverStrictComponents I A K Q H R Sh c).inclusion.base)
        (Set.range
          (compactQuotientModelOverStrictComponents I A K Q H R Sh d).inclusion.base) := by
  letI : LocallyConnectedSpace
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier :=
    compactQuotientModelOverStrict_locallyConnectedSpace I A K Q H R Sh
  exact ICMGeometry.representedConnectedComponents_pairwise _

/-- The actual ambient base model after passage to the common strict
henselization. -/
noncomputable def ambientModelOverStrict
    (Sh : Va3CommonStrictHenselization D) :
    IntegralModelScheme Sh.carrier where
  carrier := ICMBaseChange.baseChangeModel Sh.targetBase
    D.baseModelOverTargetPrime.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct Sh.targetBase
    D.baseModelOverTargetPrime.structureMorphism

/-- Smoothness over the Noetherian strict base makes the ambient model
locally Noetherian. -/
theorem ambientModelOverStrict_isLocallyNoetherian
    (Sh : Va3CommonStrictHenselization D) :
    IsLocallyNoetherian (ambientModelOverStrict Sh).carrier := by
  letI : Smooth (ambientModelOverStrict Sh).structureMorphism :=
    ICMBaseChange.baseChange_smooth Sh.targetBase
      D.baseModelOverTargetPrime.structureMorphism
      D.baseModelOverTargetPrime_smooth
  exact LocallyOfFiniteType.isLocallyNoetherian
    (ambientModelOverStrict Sh).structureMorphism

/-- The ambient model over the common strict base is locally connected. -/
theorem ambientModelOverStrict_locallyConnectedSpace
    (Sh : Va3CommonStrictHenselization D) :
    LocallyConnectedSpace (ambientModelOverStrict Sh).carrier := by
  letI : IsLocallyNoetherian (ambientModelOverStrict Sh).carrier :=
    ambientModelOverStrict_isLocallyNoetherian Sh
  exact ICMGeometry.isLocallyNoetherian_locallyConnectedSpace _

/-- The genuine represented connected components of the ambient model over
the common strict base. -/
noncomputable def ambientModelOverStrictComponents
    (Sh : Va3CommonStrictHenselization D)
    (c : _root_.ConnectedComponents (ambientModelOverStrict Sh).carrier) :
    SchemeConnectedComponent (ambientModelOverStrict Sh).carrier := by
  letI : LocallyConnectedSpace (ambientModelOverStrict Sh).carrier :=
    ambientModelOverStrict_locallyConnectedSpace Sh
  exact ICMGeometry.representedConnectedComponents _ c

/-- The represented ambient components cover the entire strict-base
change. -/
theorem ambientModelOverStrictComponents_cover
    (Sh : Va3CommonStrictHenselization D) :
    (⋃ c, Set.range
      (ambientModelOverStrictComponents Sh c).inclusion.base) = Set.univ := by
  letI : LocallyConnectedSpace (ambientModelOverStrict Sh).carrier :=
    ambientModelOverStrict_locallyConnectedSpace Sh
  exact ICMGeometry.representedConnectedComponents_cover _

/-- Distinct represented ambient components have disjoint ranges. -/
theorem ambientModelOverStrictComponents_pairwise
    (Sh : Va3CommonStrictHenselization D) :
    Pairwise fun c d : _root_.ConnectedComponents
      (ambientModelOverStrict Sh).carrier =>
      Disjoint
        (Set.range (ambientModelOverStrictComponents Sh c).inclusion.base)
        (Set.range (ambientModelOverStrictComponents Sh d).inclusion.base) := by
  letI : LocallyConnectedSpace (ambientModelOverStrict Sh).carrier :=
    ambientModelOverStrict_locallyConnectedSpace Sh
  exact ICMGeometry.representedConnectedComponents_pairwise _

/-- The actual strict-henselian scalar extension of the compact-quotient map
whose connected components are compared in Va3 Lemma 6.2.3. -/
noncomputable def strictHenselianCompactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D) :
    ICMBaseChange.baseChangeModel Sh.targetBase
        (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism ⟶
      ICMBaseChange.baseChangeModel Sh.targetBase
        D.baseModelOverTargetPrime.structureMorphism :=
  ICMBaseChange.baseChangeMap Sh.targetBase
    (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
    (Q.componentInducedCompactQuotientToAmbient_over
      I A K H R P hrestrict hEP)

/-- Va3 3.2.15's compact-level open immersion remains open after passage to
the common strict henselization. -/
theorem strictHenselianCompactQuotientToAmbient_isOpenImmersion_of_remark3215
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2) :
    IsOpenImmersion (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) := by
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (ICMBaseChange.isPullback_baseChangeMap Sh.targetBase
      (Q.componentInducedCompactQuotientToAmbient
        I A K H R P hrestrict hEP)
      (Q.componentInducedCompactQuotientToAmbient_over
        I A K H R P hrestrict hEP)) V.integral_isOpenImmersion

/-- The same strict-base-changed map remains a closed immersion. -/
theorem strictHenselianCompactQuotientToAmbient_isClosedImmersion_of_remark3215
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2) :
    IsClosedImmersion (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) := by
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (ICMBaseChange.isPullback_baseChangeMap Sh.targetBase
      (Q.componentInducedCompactQuotientToAmbient
        I A K H R P hrestrict hEP)
      (Q.componentInducedCompactQuotientToAmbient_over
        I A K H R P hrestrict hEP)) V.integral_isClosedImmersion

/-- The map on genuine connected-component classes induced by the actual
strict-base-changed compact-quotient morphism. -/
noncomputable def strictHenselianCompactQuotientComponentIndexMap
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D) :
    _root_.ConnectedComponents
        (compactQuotientModelOverStrict I A K Q H R Sh).carrier →
      _root_.ConnectedComponents (ambientModelOverStrict Sh).carrier :=
  ICMGeometry.mappedConnectedComponentIndex
    (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh)

/-- The actual restriction of the strict compact-quotient morphism to a
genuine represented source component and its canonically selected ambient
component. -/
noncomputable def strictHenselianCompactQuotientComponentMap
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    (c : _root_.ConnectedComponents
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier) :
    (compactQuotientModelOverStrictComponents I A K Q H R Sh c).carrier ⟶
      (ambientModelOverStrictComponents Sh
        (strictHenselianCompactQuotientComponentIndexMap
          I A K Q H R P hrestrict hEP Sh c)).carrier := by
  letI : LocallyConnectedSpace
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier :=
    compactQuotientModelOverStrict_locallyConnectedSpace I A K Q H R Sh
  letI : LocallyConnectedSpace (ambientModelOverStrict Sh).carrier :=
    ambientModelOverStrict_locallyConnectedSpace Sh
  exact ICMGeometry.representedConnectedComponentsMap
    (X := (compactQuotientModelOverStrict I A K Q H R Sh).carrier)
    (Y := (ambientModelOverStrict Sh).carrier)
    (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) c

@[reassoc (attr := simp)]
theorem strictHenselianCompactQuotientComponentMap_comp
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    (c : _root_.ConnectedComponents
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier) :
    strictHenselianCompactQuotientComponentMap
          I A K Q H R P hrestrict hEP Sh c ≫
        (ambientModelOverStrictComponents Sh
          (strictHenselianCompactQuotientComponentIndexMap
            I A K Q H R P hrestrict hEP Sh c)).inclusion =
      (compactQuotientModelOverStrictComponents
          I A K Q H R Sh c).inclusion ≫
        Q.strictHenselianCompactQuotientToAmbient
          I A K H R P hrestrict hEP Sh := by
  letI : LocallyConnectedSpace
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier :=
    compactQuotientModelOverStrict_locallyConnectedSpace I A K Q H R Sh
  letI : LocallyConnectedSpace (ambientModelOverStrict Sh).carrier :=
    ambientModelOverStrict_locallyConnectedSpace Sh
  exact ICMGeometry.representedConnectedComponentsMap_comp
    (X := (compactQuotientModelOverStrict I A K Q H R Sh).carrier)
    (Y := (ambientModelOverStrict Sh).carrier)
    (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) c

/-- Va3 3.2.15 identifies each canonical strict compact-quotient component
with the ambient component selected by the actual map. -/
theorem strictHenselianCompactQuotientComponentMap_isIso_of_remark3215
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (c : _root_.ConnectedComponents
      (compactQuotientModelOverStrict I A K Q H R Sh).carrier) :
    IsIso (strictHenselianCompactQuotientComponentMap
      I A K Q H R P hrestrict hEP Sh c) := by
  letI : LocallyConnectedSpace
      (ICMBaseChange.baseChangeModel Sh.targetBase
        (Q.componentInducedCompactQuotientModel
          I A K H R).structureMorphism) :=
    compactQuotientModelOverStrict_locallyConnectedSpace I A K Q H R Sh
  letI : LocallyConnectedSpace
      (ICMBaseChange.baseChangeModel Sh.targetBase
        D.baseModelOverTargetPrime.structureMorphism) :=
    ambientModelOverStrict_locallyConnectedSpace Sh
  letI : IsOpenImmersion (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) :=
    Q.strictHenselianCompactQuotientToAmbient_isOpenImmersion_of_remark3215
      I A K H R P hrestrict hEP Sh V
  letI : IsClosedImmersion (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) :=
    Q.strictHenselianCompactQuotientToAmbient_isClosedImmersion_of_remark3215
      I A K H R P hrestrict hEP Sh V
  exact ICMGeometry.representedConnectedComponentsMap_isIso_of_open_closed
    (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) c

/-- Distinct strict compact-quotient components map to distinct ambient
components under the Va3 3.2.15 open-and-closed embedding. -/
theorem strictHenselianCompactQuotientComponentIndexMap_injective_of_remark3215
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2) :
    Function.Injective (strictHenselianCompactQuotientComponentIndexMap
      I A K Q H R P hrestrict hEP Sh) := by
  letI : LocallyConnectedSpace
      (ICMBaseChange.baseChangeModel Sh.targetBase
        (Q.componentInducedCompactQuotientModel
          I A K H R).structureMorphism) :=
    compactQuotientModelOverStrict_locallyConnectedSpace I A K Q H R Sh
  letI : LocallyConnectedSpace
      (ICMBaseChange.baseChangeModel Sh.targetBase
        D.baseModelOverTargetPrime.structureMorphism) :=
    ambientModelOverStrict_locallyConnectedSpace Sh
  letI : IsOpenImmersion (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) :=
    Q.strictHenselianCompactQuotientToAmbient_isOpenImmersion_of_remark3215
      I A K H R P hrestrict hEP Sh V
  letI : IsClosedImmersion (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) :=
    Q.strictHenselianCompactQuotientToAmbient_isClosedImmersion_of_remark3215
      I A K H R P hrestrict hEP Sh V
  exact ICMGeometry.mappedConnectedComponentIndex_injective_of_open_closed
    (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh)

/-- **The componentwise strict-henselian comparison in the last sentence of
Va3 Lemma 6.2.3.**

The source components cover the actual scalar-extended compact quotient.
Each is identified, along the actual scalar-extended finite-Shimura map, with
a genuine connected component of the scalar-extended ambient model.  The
index is the family of actual strict-henselian connected components, not the
family of generic Hecke-orbit components: a generic connected component can
split after scalar extension.  Distinct target components are disjoint.
Their union is deliberately not required to cover the ambient model: that
union is precisely the open locus constructed from the comparison.

This is the narrow actual-object-indexed boundary for Va3 Lemma 6.2.3,
lines 4709--4714, using Remarks 3.2.14--3.2.15 and the common strict
henselization from `[Mi3, 4.7]`/EGA IV, Section 18.8.  It contains no open-
immersion, normalization, extension-property, or integral-canonical-model
conclusion. -/
structure Va3StrictHenselianCompactQuotientComponentComparison
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D) where
  /-- The actual indexing family of connected components after passage to
  the common strict henselization.  It is deliberately independent of the
  generic Hecke-orbit index. -/
  ComponentIndex : Type
  sourceComponent : ComponentIndex → SchemeConnectedComponent
    (ICMBaseChange.baseChangeModel Sh.targetBase
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism)
  targetComponent : ComponentIndex → SchemeConnectedComponent
    (ICMBaseChange.baseChangeModel Sh.targetBase
      D.baseModelOverTargetPrime.structureMorphism)
  comparison : ∀ U, SchemeConnectedComponentIsoAlong
    (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) (sourceComponent U) (targetComponent U)
  source_cover :
    (⋃ U, Set.range (sourceComponent U).inclusion.base) = Set.univ
  target_pairwise : Pairwise fun U V =>
    Disjoint (Set.range (targetComponent U).inclusion.base)
      (Set.range (targetComponent V).inclusion.base)

/-- Once the source-specific component theorem proves that the canonical
restrictions are isomorphisms and that distinct source components remain
distinct, all remaining strict comparison data are internal deductions. -/
noncomputable def strictHenselianCompactQuotientComponentComparison_of_maps
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    (hiso : ∀ c, IsIso
      (strictHenselianCompactQuotientComponentMap
        I A K Q H R P hrestrict hEP Sh c))
    (hinjective : Function.Injective
      (strictHenselianCompactQuotientComponentIndexMap
        I A K Q H R P hrestrict hEP Sh)) :
    Va3StrictHenselianCompactQuotientComponentComparison
      I A K Q H R P hrestrict hEP Sh where
  ComponentIndex := _root_.ConnectedComponents
    (compactQuotientModelOverStrict I A K Q H R Sh).carrier
  sourceComponent := compactQuotientModelOverStrictComponents
    I A K Q H R Sh
  targetComponent := fun c => ambientModelOverStrictComponents Sh
    (strictHenselianCompactQuotientComponentIndexMap
      I A K Q H R P hrestrict hEP Sh c)
  comparison := fun c => by
    letI : IsIso (strictHenselianCompactQuotientComponentMap
        I A K Q H R P hrestrict hEP Sh c) := hiso c
    exact
      { iso := asIso (strictHenselianCompactQuotientComponentMap
          I A K Q H R P hrestrict hEP Sh c)
        commutes := strictHenselianCompactQuotientComponentMap_comp
          I A K Q H R P hrestrict hEP Sh c }
  source_cover := compactQuotientModelOverStrictComponents_cover
    I A K Q H R Sh
  target_pairwise := by
    intro c d hcd
    exact ambientModelOverStrictComponents_pairwise Sh
      (fun heq => hcd (hinjective heq))

/-- **The strict-henselian component comparison derived from Va3
3.2.14--3.2.15.**  All component families, restrictions, isomorphisms,
coverage, and disjointness are now canonical consequences of the actual
compact-level morphism. -/
noncomputable def strictHenselianCompactQuotientComponentComparison_of_remark3215
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2) :
    Va3StrictHenselianCompactQuotientComponentComparison
      I A K Q H R P hrestrict hEP Sh :=
  strictHenselianCompactQuotientComponentComparison_of_maps
    I A K Q H R P hrestrict hEP Sh
    (fun c => Q.strictHenselianCompactQuotientComponentMap_isIso_of_remark3215
      I A K H R P hrestrict hEP Sh V c)
    (Q.strictHenselianCompactQuotientComponentIndexMap_injective_of_remark3215
      I A K H R P hrestrict hEP Sh V)

namespace Va3StrictHenselianCompactQuotientComponentComparison

/-- The strict-henselian component comparison makes the scalar-extended
compact-quotient morphism an open immersion. -/
theorem baseChange_isOpenImmersion
    (V : Va3StrictHenselianCompactQuotientComponentComparison
      I A K Q H R P hrestrict hEP Sh) :
    IsOpenImmersion (Q.strictHenselianCompactQuotientToAmbient
      I A K H R P hrestrict hEP Sh) := by
  let f := Q.strictHenselianCompactQuotientToAmbient
    I A K H R P hrestrict hEP Sh
  have hfInjective : Function.Injective f.base := by
    intro x y hxy
    have hx : x ∈ ⋃ U, Set.range (V.sourceComponent U).inclusion.base := by
      rw [V.source_cover]
      exact Set.mem_univ x
    have hy : y ∈ ⋃ U, Set.range (V.sourceComponent U).inclusion.base := by
      rw [V.source_cover]
      exact Set.mem_univ y
    obtain ⟨U, xU, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨W, yW, rfl⟩ := Set.mem_iUnion.mp hy
    have hU (z : (V.sourceComponent U).carrier) :
        (V.targetComponent U).inclusion.base
            ((V.comparison U).iso.hom.base z) =
          f.base ((V.sourceComponent U).inclusion.base z) := by
      simpa only [Scheme.Hom.comp_base, Function.comp_apply] using
        congrArg (fun q => q.base z) (V.comparison U).commutes
    have hW (z : (V.sourceComponent W).carrier) :
        (V.targetComponent W).inclusion.base
            ((V.comparison W).iso.hom.base z) =
          f.base ((V.sourceComponent W).inclusion.base z) := by
      simpa only [Scheme.Hom.comp_base, Function.comp_apply] using
        congrArg (fun q => q.base z) (V.comparison W).commutes
    have htarget :
        (V.targetComponent U).inclusion.base
            ((V.comparison U).iso.hom.base xU) =
          (V.targetComponent W).inclusion.base
            ((V.comparison W).iso.hom.base yW) := by
      rw [hU, hW]
      exact hxy
    have hUW : U = W := by
      by_contra hne
      exact Set.disjoint_left.1 (V.target_pairwise hne)
        ⟨_, rfl⟩ ⟨_, htarget.symm⟩
    subst W
    have hiso : (V.comparison U).iso.hom.base xU =
        (V.comparison U).iso.hom.base yW :=
      (V.targetComponent U).inclusion.isOpenEmbedding.injective htarget
    have hxy' : xU = yW :=
      (V.comparison U).iso.hom.isOpenEmbedding.injective hiso
    exact congrArg (V.sourceComponent U).inclusion.base hxy'
  apply IsOpenImmersion.of_forall_source_exists f hfInjective
  intro x
  have hx : x ∈ ⋃ U, Set.range (V.sourceComponent U).inclusion.base := by
    rw [V.source_cover]
    exact Set.mem_univ x
  obtain ⟨U, xU, rfl⟩ := Set.mem_iUnion.mp hx
  refine ⟨(V.sourceComponent U).carrier,
    (V.sourceComponent U).inclusion, inferInstance, ⟨xU, rfl⟩, ?_⟩
  rw [← (V.comparison U).commutes]
  infer_instance

end Va3StrictHenselianCompactQuotientComponentComparison

/-- Open immersion descends from the actual faithfully flat common strict
henselization.  This is the geometric conclusion of the strict-henselian
component comparison, not an external field. -/
theorem componentInducedCompactQuotientToAmbient_isOpenImmersion
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (Sh : Va3CommonStrictHenselization D)
    (V : Va3StrictHenselianCompactQuotientComponentComparison
      I A K Q H R P hrestrict hEP Sh) :
    IsOpenImmersion
      (Q.componentInducedCompactQuotientToAmbient
        I A K H R P hrestrict hEP) := by
  let f := Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP
  let fSh := Q.strictHenselianCompactQuotientToAmbient
    I A K H R P hrestrict hEP Sh
  let pY := ICMBaseChange.baseChangeProj Sh.targetBase
    D.baseModelOverTargetPrime.structureMorphism
  have hpb := ICMBaseChange.isPullback_baseChangeMap Sh.targetBase f
    (Q.componentInducedCompactQuotientToAmbient_over
      I A K H R P hrestrict hEP)
  have hcover :
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) pY := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ICMBaseChange.surjective_baseChangeProj
        (B := Sh.targetBase) (by infer_instance)
        D.baseModelOverTargetPrime.structureMorphism
    · exact ICMBaseChange.flat_baseChangeProj
        (B := Sh.targetBase) (by infer_instance)
        D.baseModelOverTargetPrime.structureMorphism
    · exact ICMBaseChange.quasiCompact_baseChangeProj Sh.targetBase
        D.baseModelOverTargetPrime.structureMorphism
  apply MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip hcover
  change IsOpenImmersion fSh
  exact V.baseChange_isOpenImmersion

/-! ### Identification with the constructed target normalization -/

/-- **Va3's compact quotient projection is pro-finite.**

Va3 2.9 explicitly warns that the infinite-level morphism is not finite but
is *pro-finite*, and 3.2.2(1), 3.2.14 describe it as the projective limit of
finite etale levels.  In particular the actual compact-quotient projection is
integral.  The repository's current `VasiuProEtaleCoverData` remembers the
etale tower and its limit but does not retain finiteness of the levels, so this
single source clause records precisely the missing pro-finite consequence on
the already constructed quotient projection.  It contains no ambient map,
normalization comparison, extension property, or ICM conclusion. -/
structure Va3CompactQuotientProFinite
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) : Prop where
  projection_integral : IsIntegralHom R.quotient.proj

/-- **The pro-finiteness clause is unconditional when the compact-quotient
projection is an isomorphism.**

At an index where the chosen compact open subgroup `𝒽₀` acts trivially on the
Mumford-descended component, the finite-level quotient `C_p/𝒽₀` is `C_p` itself
and the projection is the identity: a finite étale stage of the tower, hence
integral.  This is the "projective limit of finite étale levels" of
[Va3, 2.9, 3.2.2 1)] in the case of a tower that is constant. -/
theorem va3CompactQuotientProFinite_of_isIso
    {I : Va3SourceIntegralComponent D E C} {A : E.SourceExtensionData}
    {K : I.BaseChangeCompatibility}
    {Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)}
    {H : Va3TargetComponentStabilizerData D E C}
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    [IsIso R.quotient.proj] :
    Va3CompactQuotientProFinite I A K Q H R :=
  ⟨inferInstance⟩

/-- Pro-finite integrality is preserved by the componentwise pullback used to
assemble the global compact-quotient projection. -/
theorem componentInducedCompactQuotientProjection_integral
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    IsIntegralHom
      (Q.componentInducedCompactQuotientProjection I A K H R) := by
  letI : IsIntegralHom R.quotient.proj := F.projection_integral
  unfold componentInducedCompactQuotientProjection
  infer_instance

/-- The global component-induced ambient map is integral: it factors through
the pro-finite compact-quotient projection followed by Va3 3.2.15's actual
closed immersion.  This avoids the false shortcut that an arbitrary infinite
coproduct of integral component maps is integral. -/
theorem componentInducedToAmbient_integral
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    IsIntegralHom
      (Q.componentInducedToAmbient I A K H P hrestrict hEP) := by
  rw [← Q.componentInducedCompactQuotient_factorization
    I A K H R P hrestrict hEP]
  letI : IsIntegralHom
      (Q.componentInducedCompactQuotientProjection I A K H R) :=
    Q.componentInducedCompactQuotientProjection_integral I A K H R F
  letI : IsClosedImmersion
      (Q.componentInducedCompactQuotientToAmbient
        I A K H R P hrestrict hEP) := V.integral_isClosedImmersion
  infer_instance

/-- The full target generic Shimura variety maps into the component-induced
integral model by the inverse of its already proved generic-fibre
identification followed by the actual generic-fibre projection. -/
noncomputable def componentInducedGenericToModel
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    D.targetGenericShimuraVariety.carrier ⟶
      (Q.componentInducedTargetModel I A K H).carrier :=
  (Q.componentInducedTargetGenericIso I A K H).inv ≫
    ICMGeometry.genericFibreProj
      (Q.componentInducedTargetModel I A K H).structureMorphism

/-- The preceding generic map followed by the component-induced ambient map
is the canonical target generic Shimura morphism. -/
theorem componentInducedGenericToModel_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    componentInducedGenericToModel I A K Q H ≫
        Q.componentInducedToAmbient I A K H P hrestrict hEP =
      (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom := by
  apply (cancel_epi (Q.componentInducedTargetGenericIso I A K H).hom).mp
  simpa only [componentInducedGenericToModel, Category.assoc,
    Iso.hom_inv_id_assoc] using
      (Q.componentInducedTargetGenericIso_toAmbient
        I A K H P hrestrict hEP).symm

instance componentInducedGenericToModel_quasiCompact
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    QuasiCompact (componentInducedGenericToModel I A K Q H) := by
  letI : QuasiCompact
      (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiCompact D.targetPrime.localRing
  let r := (Q.componentInducedTargetModel I A K H).structureMorphism
  letI : QuasiCompact (ICMGeometry.genericFibreProj r) := by
    change QuasiCompact (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  unfold componentInducedGenericToModel
  infer_instance

instance componentInducedGenericToModel_quasiSeparated
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    QuasiSeparated (componentInducedGenericToModel I A K Q H) := by
  letI : QuasiSeparated
      (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiSeparated D.targetPrime.localRing
  let r := (Q.componentInducedTargetModel I A K H).structureMorphism
  letI : QuasiSeparated (ICMGeometry.genericFibreProj r) := by
    change QuasiSeparated (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  unfold componentInducedGenericToModel
  infer_instance

set_option maxHeartbeats 1000000 in
/-- Smoothness proves that the component-induced integral model is already
normal in its displayed full target generic fibre. -/
theorem componentInducedGenericToModel_isNormalization_id
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    SchemeNormalization.IsNormalizationOfIn
      (componentInducedGenericToModel I A K Q H)
      (𝟙 (Q.componentInducedTargetModel I A K H).carrier) := by
  let r := (Q.componentInducedTargetModel I A K H).structureMorphism
  let e := (Q.componentInducedTargetGenericIso I A K H).symm
  letI : QuasiCompact
      (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiCompact D.targetPrime.localRing
  letI : QuasiSeparated
      (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiSeparated D.targetPrime.localRing
  letI : QuasiCompact (ICMGeometry.genericFibreProj r) := by
    change QuasiCompact (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiSeparated (ICMGeometry.genericFibreProj r) := by
    change QuasiSeparated (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  have h := smooth_genericFibreProj_isNormalization_id r
    (Q.componentInducedTargetModel_smooth I A K H)
  letI : QuasiCompact (e.hom ≫ ICMGeometry.genericFibreProj r) := by
    dsimp only [e, r]
    exact Q.componentInducedGenericToModel_quasiCompact I A K H
  letI : QuasiSeparated (e.hom ≫ ICMGeometry.genericFibreProj r) := by
    dsimp only [e, r]
    exact Q.componentInducedGenericToModel_quasiSeparated I A K H
  change SchemeNormalization.IsNormalizationOfIn
    (e.hom ≫ ICMGeometry.genericFibreProj r)
    (𝟙 (Q.componentInducedTargetModel I A K H).carrier)
  exact SchemeNormalization.IsNormalizationOfIn.generic_precompose_iso
    (ICMGeometry.genericFibreProj r) h e

/-- The universal morphism from the constructed global target normalization
to the component-induced model. -/
noncomputable def targetNormalizationToComponentInduced
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    (D.targetNormalizationModel
      (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ⟶
      (Q.componentInducedTargetModel I A K H).carrier := by
  let q := Q.componentInducedToAmbient I A K H P hrestrict hEP
  letI : IsIntegralHom q :=
    Q.componentInducedToAmbient_integral I A K H R P hrestrict hEP V F
  exact (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom.normalizationDesc
    (componentInducedGenericToModel I A K Q H) q
    (Q.componentInducedGenericToModel_toAmbient
      I A K H P hrestrict hEP).symm

/-- The universal global normalization comparison is an isomorphism.  Thus
the Hecke/component-induced integral model is the actual target relative
normalization constructed before the transfer theorem. -/
theorem targetNormalizationToComponentInduced_isIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    IsIso (targetNormalizationToComponentInduced
      I A K Q H R P hrestrict hEP V F) := by
  let q := Q.componentInducedToAmbient I A K H P hrestrict hEP
  let j := componentInducedGenericToModel I A K Q H
  letI : QuasiCompact j :=
    Q.componentInducedGenericToModel_quasiCompact I A K H
  letI : QuasiSeparated j :=
    Q.componentInducedGenericToModel_quasiSeparated I A K H
  letI : IsIntegralHom q :=
    Q.componentInducedToAmbient_integral I A K H R P hrestrict hEP V F
  change IsIso
    ((D.targetGenericToBaseChange D.targetGenericFunctoriality).hom.normalizationDesc
      j q
      (Q.componentInducedGenericToModel_toAmbient
        I A K H P hrestrict hEP).symm)
  exact SchemeNormalization.normalizationDesc_isIso_of_factorization
    (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom j q
    (Q.componentInducedGenericToModel_toAmbient
      I A K H P hrestrict hEP).symm
    (Q.componentInducedGenericToModel_isNormalization_id I A K H)

/-- The resulting named isomorphism between the constructed target
normalization and the component-induced target model. -/
noncomputable def targetNormalizationComponentInducedIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    (D.targetNormalizationModel
      (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ≅
      (Q.componentInducedTargetModel I A K H).carrier := by
  letI : IsIso (Q.targetNormalizationToComponentInduced
      I A K H R P hrestrict hEP V F) :=
    Q.targetNormalizationToComponentInduced_isIso
      I A K H R P hrestrict hEP V F
  exact asIso (Q.targetNormalizationToComponentInduced
    I A K H R P hrestrict hEP V F)

/-- The normalization isomorphism is the canonical one over the target-prime
ambient model. -/
theorem targetNormalizationComponentInducedIso_hom_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    (Q.targetNormalizationComponentInducedIso
        I A K H R P hrestrict hEP V F).hom ≫
        Q.componentInducedToAmbient I A K H P hrestrict hEP =
      D.targetNormalizationMorphism
        (D.targetGenericToBaseChange D.targetGenericFunctoriality) := by
  letI : IsIntegralHom
      (Q.componentInducedToAmbient I A K H P hrestrict hEP) :=
    Q.componentInducedToAmbient_integral I A K H R P hrestrict hEP V F
  change Q.targetNormalizationToComponentInduced
      I A K H R P hrestrict hEP V F ≫
        Q.componentInducedToAmbient I A K H P hrestrict hEP = _
  exact Scheme.Hom.normalizationDesc_comp
    (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom
    (componentInducedGenericToModel I A K Q H)
    (Q.componentInducedToAmbient I A K H P hrestrict hEP)
    (Q.componentInducedGenericToModel_toAmbient
      I A K H P hrestrict hEP).symm

/-- The actual target normalization covers the constructed compact
open-and-closed locus through the component-induced pro-etale projection. -/
noncomputable def targetNormalizationCompactQuotientProjection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    (D.targetNormalizationModel
      (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ⟶
      (Q.componentInducedCompactQuotientModel I A K H R).carrier :=
  (Q.targetNormalizationComponentInducedIso
      I A K H R P hrestrict hEP V F).hom ≫
    Q.componentInducedCompactQuotientProjection I A K H R

/-- **When the compact open subgroup acts trivially on `C_p`, the assembled
compact-quotient projection is an isomorphism.**

The global projection is the base change of the single projection
`C_p ⟶ C_p/𝒽₀` along the fold map of the Hecke-translate coproduct, so it
inherits invertibility from it. -/
instance componentInducedCompactQuotientProjection_isIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    [IsIso R.quotient.proj] :
    IsIso (Q.componentInducedCompactQuotientProjection I A K H R) := by
  unfold componentInducedCompactQuotientProjection
  infer_instance

/-- **The transfer output of Va3 6.2.3 is an isomorphism whenever the chosen
compact open subgroup acts trivially on the Mumford-descended component.**

The pro-etale projection from the target normalization onto the compact level
is the constructed comparison isomorphism followed by the assembled
compact-quotient projection; if the latter is invertible, so is the whole
morphism.  In particular `HasNontrivialTransfer` fails at any index at which
the compact-open level acts trivially. -/
theorem targetNormalizationCompactQuotientProjection_isIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R)
    [IsIso R.quotient.proj] :
    IsIso (Q.targetNormalizationCompactQuotientProjection
      I A K H R P hrestrict hEP V F) := by
  unfold targetNormalizationCompactQuotientProjection
  infer_instance

/-- The target normalization is a Vasiu pro-etale cover of the actual compact
open-and-closed locus. -/
theorem targetNormalizationCompactQuotientProjection_proEtale
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    ProEtale.IsVasiuProEtaleCover
      (Q.targetNormalizationCompactQuotientProjection
        I A K H R P hrestrict hEP V F) := by
  exact ProEtale.isVasiuProEtaleCover_of_iso
    (Q.targetNormalizationComponentInducedIso
      I A K H R P hrestrict hEP V F)
    (Q.componentInducedCompactQuotientProjection_proEtale I A K H R)

/-- The transported pro-etale cover followed by the open-locus immersion is
the constructed target normalization morphism. -/
theorem targetNormalizationCompactQuotientProjection_factorization
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    Q.targetNormalizationCompactQuotientProjection
        I A K H R P hrestrict hEP V F ≫
        Q.componentInducedCompactQuotientToAmbient
          I A K H R P hrestrict hEP =
      D.targetNormalizationMorphism
        (D.targetGenericToBaseChange D.targetGenericFunctoriality) := by
  rw [targetNormalizationCompactQuotientProjection, Category.assoc,
    Q.componentInducedCompactQuotient_factorization I A K H R P hrestrict hEP]
  exact Q.targetNormalizationComponentInducedIso_hom_toAmbient
    I A K H R P hrestrict hEP V F

/-- In the reverse direction, the normalization isomorphism respects the
arithmetic structure morphisms. -/
theorem targetNormalizationComponentInducedIso_inv_structure
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    (Q.targetNormalizationComponentInducedIso
        I A K H R P hrestrict hEP V F).inv ≫
        (D.targetNormalizationModel
          (D.targetGenericToBaseChange
            D.targetGenericFunctoriality)).structureMorphism =
      (Q.componentInducedTargetModel I A K H).structureMorphism := by
  let g := D.targetGenericToBaseChange D.targetGenericFunctoriality
  let e := Q.targetNormalizationComponentInducedIso
    I A K H R P hrestrict hEP V F
  let q := Q.componentInducedToAmbient I A K H P hrestrict hEP
  have hq : e.inv ≫ D.targetNormalizationMorphism g = q := by
    rw [← Q.targetNormalizationComponentInducedIso_hom_toAmbient
      I A K H R P hrestrict hEP V F]
    simp [e, q]
  calc
    e.inv ≫ (D.targetNormalizationModel g).structureMorphism =
        (e.inv ≫ D.targetNormalizationMorphism g) ≫
          D.baseModelOverTargetPrime.structureMorphism := by rfl
    _ = q ≫ D.baseModelOverTargetPrime.structureMorphism := by rw [hq]
    _ = (Q.componentInducedTargetModel I A K H).structureMorphism := by
      dsimp only [q]
      rw [← Q.componentInducedCompactQuotient_factorization
        I A K H R P hrestrict hEP, Category.assoc,
        Q.componentInducedCompactQuotientToAmbient_over
          I A K H R P hrestrict hEP,
        Q.componentInducedCompactQuotientProjection_over I A K H R]

/-- The actual constructed target normalization is an integral canonical
model, transported from the component-induced model identified above. -/
theorem targetNormalizationModel_isICM
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (SFF : Va3SelectedSourceComponentFaithfulFlatness I)
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
  B.IsIntegralCanonicalModel D.targetGroup
      D.targetFiniteAdelicLevel D.targetDatum
      (S.reflexField D.targetDatum) D.targetPrime
      (D.targetNormalizationModel
        (D.targetGenericToBaseChange D.targetGenericFunctoriality)) := by
  let M := Q.componentInducedTargetModel I A K H
  have hM : B.IsIntegralCanonicalModel D.targetGroup
      D.targetFiniteAdelicLevel D.targetDatum
      (S.reflexField D.targetDatum) D.targetPrime M :=
    ⟨Q.componentInducedTargetGenericIso I A K H,
      Q.componentInducedTargetModel_isICM I A K H N SFF⟩
  exact ModelGeometryBoundary.IsIntegralCanonicalModel.of_iso B hM
    (Q.targetNormalizationComponentInducedIso
      I A K H R P hrestrict hEP V F).symm
    (Q.targetNormalizationComponentInducedIso_inv_structure
      I A K H R P hrestrict hEP V F)

/-- **Va3 Lemma 6.2.3 from the source-shaped component construction.**

The source/component, effective descent, compact quotient, generic embedding,
and Remark 3.2.15 inputs determine the required open locus and pro-etale
normalization cover.  The conclusion is assembled from the preceding proved
normalization comparison and ICM transport; no transfer conclusion is an
input. -/
noncomputable def va3Lemma623TransferTheorem
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (SFF : Va3SelectedSourceComponentFaithfulFlatness I)
    (T : Va3CompactQuotientExtensionPropertyDescent I A K Q H R)
    (G : Va3CompactLevelGenericClosedEmbedding
      I A K Q H R P hrestrict hEP)
    (hp2 : p ≠ 2)
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G
        (Q.componentInducedCompactQuotientModel_isICM
          I A K H R N SFF T)
        (ambientModel_isICM hrestrict hEP) hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    Va3Lemma623TransferTheorem D where
  apply_theorem := by
    intro _ _ _ _ _
    refine ⟨(Q.componentInducedCompactQuotientModel I A K H R).carrier,
      Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP,
      Q.targetNormalizationCompactQuotientProjection
        I A K H R P hrestrict hEP V F, ?_⟩
    exact ⟨V.integral_isOpenImmersion,
      Q.targetNormalizationCompactQuotientProjection_proEtale
        I A K H R P hrestrict hEP V F,
      Q.targetNormalizationCompactQuotientProjection_factorization
        I A K H R P hrestrict hEP V F,
      Q.targetNormalizationModel_isICM
        I A K H R P hrestrict hEP N SFF V F⟩

/-- The complete source-shaped input to Va3 Lemma 6.2.3.  Every field is
either a constructed intermediate object or one of the narrow source clauses
used above; the transfer conclusion itself is not a field. -/
structure Va3Lemma623SourceData
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  E : Va3FiniteGaloisBase D.targetPrime.localRing
  C : Va3GenericComponentComparison D E
  I : Va3SourceIntegralComponent D E C
  A : E.SourceExtensionData
  K : I.BaseChangeCompatibility
  Q : Va3EffectiveGaloisComponentDescent
    (I.galoisComponentDescentDatum A K)
  H : Va3TargetComponentStabilizerData D E C
  R : Va3TargetComponentCompactQuotientData I A K Q H
  P : Va3FiniteAdelicMapCompatibility D E C H
  hrestrict : ∀ {Y : Scheme.{0}}
    (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
    D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
      D.baseGenericShimuraVariety.testClass.IsHealthyRegular
        (fY ≫ D.arithmeticBaseMap.baseMap)
  /-- **The old finite-level extension property of the base model** (iteration 4: an explicit
  input of Va3 6.2.3's component step, no longer a field of the transfer data).  It is false
  for real non-compact data; replacing it by the all-level extension property is the open
  step of the corrected transfer path. -/
  hEP : D.BaseFiniteLevelEP
  N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
    D.targetGenericShimuraVariety.testClass
  SFF : Va3SelectedSourceComponentFaithfulFlatness I
  T : Va3CompactQuotientExtensionPropertyDescent I A K Q H R
  G : Va3CompactLevelGenericClosedEmbedding I A K Q H R P hrestrict hEP
  hp2 : p ≠ 2
  V : Va3Remark3215CompactLevelOpenClosed
    I A K Q H R P hrestrict hEP G
      (Q.componentInducedCompactQuotientModel_isICM
        I A K H R N SFF T)
      (ambientModel_isICM hrestrict hEP) hp2
  F : Va3CompactQuotientProFinite I A K Q H R

namespace Va3Lemma623SourceData

/-- The general Va3 transfer theorem derived from its source-shaped data. -/
noncomputable def toTransferTheorem
    (X : Va3Lemma623SourceData D) : Va3Lemma623TransferTheorem D :=
  va3Lemma623TransferTheorem X.I X.A X.K X.Q X.H X.R X.P X.hrestrict X.hEP
    X.N X.SFF X.T X.G X.hp2 X.V X.F

end Va3Lemma623SourceData

end Va3EffectiveGaloisComponentDescent

end VasiuICM

#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.Va3StrictHenselianCompactQuotientComponentComparison.baseChange_isOpenImmersion
#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.componentInducedCompactQuotientToAmbient_isOpenImmersion
#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.descendedComponentOverStrictIsoSourceComponent_over
#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.descendedComponentOverStrictIsoSourceComponent_projection
