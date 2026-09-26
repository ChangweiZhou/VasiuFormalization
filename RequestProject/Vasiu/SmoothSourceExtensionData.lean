import RequestProject.Vasiu.StandardModularVa3ReflexGaloisBase

/-!
# The healthy-base-change datum of Va3, Lemma 6.2.3, for the smooth test class

Va3, Lemma 6.2.3 (`Va3_src/Va3_2003.tex`, line 4712) extends the auxiliary
source model to the finite Galois reflex base before descending.  The exact
package of base-change facts used there is
`VasiuICM.Va3FiniteGaloisBase.SourceExtensionData` (the field `A` of
`Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData`), with seven
clauses: a healthy-regular test class over the Galois extension ring, two
cartesian generic squares, two healthy-regular base-change theorems, density of
the generic fibre of every test scheme, and the fpqc-torsor property of every
scalar extension of the generic Galois cover.

This module proves all seven at once whenever

* the finite Galois base is the *trivial* one, `VasiuICM.trivialGaloisBase`,
  which is Va3's own base whenever the source and target reflex fields
  coincide, and
* the ambient boundary interprets healthy regularity by the smooth test class
  `ICMGeometry.HealthyRegularTestClass.smoothTestClass`, for which Va3's
  quoted stability statements are theorems rather than assumptions.

The mathematical content is in the two general theorems

* `VasiuICM.ICMGeometry.denseRange_genericInclusion` — for a domain `O`, the
  generic point `Spec Frac(O) → Spec O` has dense image;
* `VasiuICM.ICMGeometry.denseRange_genericFibreProj_of_smooth` — hence the
  generic fibre `Y_K` of a *smooth* `O`-scheme `Y` is dense in `Y`, because a
  smooth morphism is (universally) open and the preimage of a dense subset
  under an open map is dense.  This is the exact clause `genericFibre_dense`,
  which Va3 uses when restricting an extension-property extension to an
  open-and-closed component;

together with

* `VasiuICM.FiniteGroupQuotient.isGlobalFpqcTorsor_of_isIso` — an invariant
  isomorphism is a global fpqc torsor for any action, since its kernel pair is
  the identity pair, which is exactly the degenerate case of Va3's generic
  Galois cover when the Galois group is trivial.

The resulting datum is `VasiuICM.trivialGaloisBase_sourceExtensionData`.
Nothing here asserts a component comparison, a descent datum, a model, or a
transfer conclusion.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM

/-! ## 1. The generic fibre of a smooth scheme over a domain is dense -/

namespace ICMGeometry

/-- **The generic point of the spectrum of a domain is dense.**

`Spec Frac(O) ⟶ Spec O` is the comap of an injective ring map, so its range is
dense.  This is the topological input behind the `genericFibre_dense` clause of
Va3 6.2.3's healthy-base-change package. -/
theorem denseRange_genericInclusion (O : Type) [CommRing O] [IsDomain O] :
    DenseRange (genericInclusion O).base := by
  have hker : RingHom.ker (algebraMap O (FractionRing O)) = ⊥ :=
    (RingHom.ker_eq_bot_iff_eq_zero _).2 fun x hx =>
      IsFractionRing.injective O (FractionRing O) (by simpa using hx)
  have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (f := algebraMap O (FractionRing O))).2 (by rw [hker]; exact bot_le)
  simpa [genericInclusion] using h

/-- **The generic fibre of a smooth scheme over a domain is dense in it.**

This is the clause `genericFibre_dense` of
`Va3FiniteGaloisBase.SourceExtensionData` for the smooth test class: a smooth
morphism is universally open, the range of the generic fibre projection is the
preimage of the generic point, and the preimage of a dense subset under an open
map is dense.  Va3 uses exactly this when it restricts an extension of a
morphism to an open-and-closed component of a test scheme. -/
theorem denseRange_genericFibreProj_of_smooth {O : Type} [CommRing O] [IsDomain O]
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O) (h : Smooth fY) :
    DenseRange (genericFibreProj fY).base := by
  haveI := h
  have hdense : Dense ((fY.base) ⁻¹' Set.range (genericInclusion O).base) :=
    (denseRange_genericInclusion O).preimage fY.isOpenMap
  have hr := Scheme.Pullback.range_fst fY (genericInclusion O)
  rw [DenseRange, genericFibreProj]
  exact hr ▸ hdense

end ICMGeometry

/-! ## 2. An invariant isomorphism is a global fpqc torsor -/

namespace FiniteGroupQuotient

open FiniteLevel

/-- **An invariant isomorphism is an actual global fpqc torsor.**

If the projection `π` is an isomorphism then it is affine, flat and surjective,
and its kernel pair is the identity pair, so the graph section of the identity
automorphism is itself an isomorphism and the graph sections are trivially
jointly epimorphic.  This is the degenerate case of Va3 6.2.3's generic Galois
cover in which the Galois group is trivial — the case that occurs whenever the
source and target reflex fields coincide. -/
theorem isGlobalFpqcTorsor_of_isIso {Γ : Type} [Group Γ] {S M : Scheme.{0}}
    {f : M ⟶ S} (ρ : HeckeAction Γ f) (H : Subgroup Γ) {Q : Scheme.{0}}
    (π : M ⟶ Q) [IsIso π] (hinv : ∀ γ ∈ H, (ρ γ).toHom ≫ π = π) :
    IsGlobalFpqcTorsor ρ H π := by
  refine ⟨hinv, inferInstance, inferInstance, inferInstance, ?_⟩
  intro Z u₁ u₂ hu
  have h1 := hu 1 H.one_mem
  have hone : (ρ (1 : Γ)).toHom = 𝟙 M := by
    rw [map_one]; rfl
  have hgraph : torsorGraph π ((ρ (1 : Γ)).toHom) (hinv 1 H.one_mem) =
      (IsKernelPair.id_of_mono π).isoPullback.hom := by
    apply pullback.hom_ext
    · rw [torsorGraph_fst]
      simp
    · rw [torsorGraph_snd, hone]
      simp
  rw [hgraph] at h1
  exact (cancel_epi (IsKernelPair.id_of_mono π).isoPullback.hom).1 h1

end FiniteGroupQuotient

/-! ## 3. The healthy-base-change datum at the trivial Galois base -/

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}}
  {Lb : GoodEmbeddingBoundary.{0}} {B : ModelGeometryBoundary S}

/-- The trivial Galois base has the target reflex-prime ring as its extension
ring, so the smooth test class over that ring is a healthy-regular test class
over the Galois extension. -/
theorem trivialGaloisBase_extensionRing
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    [IsDomain D.targetPrime.localRing] :
    (trivialGaloisBase D.targetPrime.localRing).extensionRing =
      D.targetPrime.localRing := rfl

/-- **The `A` field of Va3, Lemma 6.2.3, at the trivial Galois base and the
smooth test class.**

All seven clauses of `Va3FiniteGaloisBase.SourceExtensionData` are proved:

* the test class over the Galois extension ring is the smooth one;
* the generic square of the target extension is cartesian because the extension
  is the identity (`ICMBaseChange.isCartesian_id`), and the generic square of
  the composite source extension is cartesian because it *is* the arithmetic
  reflex-prime square, which is cartesian for every transfer datum
  (`CorrectedPreabelianTransferData.arithmeticBaseMap_cartesian`);
* both healthy-regular base-change theorems are the smooth-morphism theorem
  `ICMBaseChange.healthyRegularBaseChange_smooth`, applied to the identity and
  to the arithmetic base map, which is assumed smooth (at the modular indices
  it is an isomorphism);
* density of the generic fibre is
  `ICMGeometry.denseRange_genericFibreProj_of_smooth`;
* the generic Galois cover is the identity, so every scalar extension of it is
  an isomorphism and hence a global fpqc torsor for the trivial group
  (`FiniteGroupQuotient.isGlobalFpqcTorsor_of_isIso`).

The last field, `sourceEP`, is supplied by the old derivation from `hEP :
D.CoverFiniteLevelEP` (iteration 4: the finite-level extension property of `M₁` is an
explicit hypothesis, no longer a field of the transfer data).

The two test-class hypotheses say that the ambient boundary interprets Vasiu's
healthy regular schemes by the smooth ones; they hold at the fixed modular
boundary of `StandardModularFixedModelBoundary`. -/
def trivialGaloisBase_sourceExtensionData
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    [IsDomain D.targetPrime.localRing]
    (hcover : D.coverGenericShimuraVariety.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass D.basePrime.localRing)
    (htarget : D.targetGenericShimuraVariety.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass D.targetPrime.localRing)
    (hsmooth : Smooth D.arithmeticBaseMap.baseMap)
    (hEP : D.CoverFiniteLevelEP) :
    (trivialGaloisBase D.targetPrime.localRing).SourceExtensionData where
  testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass D.targetPrime.localRing
  sourceCartesian := by
    have h := D.arithmeticBaseMap_cartesian
    simpa [Va3FiniteGaloisBase.sourceBase, ICMBaseChange.ArithmeticBaseMap.comp,
      ICMBaseChange.IsCartesian, ICMBaseChange.ArithmeticBaseMap.id] using h
  sourceHealthyBaseChange := by
    rw [hcover]
    refine ICMBaseChange.healthyRegularBaseChange_smooth _ ?_
    show Smooth ((ICMBaseChange.ArithmeticBaseMap.id _).baseMap ≫
      D.arithmeticBaseMap.baseMap)
    rw [ArithmeticBaseMap.id_baseMap, Category.id_comp]
    exact hsmooth
  targetCartesian := ICMBaseChange.isCartesian_id _
  targetHealthyBaseChange := by
    rw [htarget]
    refine ICMBaseChange.healthyRegularBaseChange_smooth _ ?_
    rw [trivialGaloisBase_base, ArithmeticBaseMap.id_baseMap]
    exact inferInstanceAs (Smooth (𝟙 (ICMGeometry.baseScheme D.targetPrime.localRing)))
  genericFibre_dense := fun fY hY =>
    ICMGeometry.denseRange_genericFibreProj_of_smooth fY hY
  genericScalarExtensionTorsor := by
    intro X xK
    haveI : IsIso (trivialGaloisBase D.targetPrime.localRing).base.genericMap := by
      rw [trivialGaloisBase_base, ArithmeticBaseMap.id_genericMap]
      exact inferInstanceAs (IsIso (𝟙 (ICMGeometry.genericBase D.targetPrime.localRing)))
    exact FiniteGroupQuotient.isGlobalFpqcTorsor_of_isIso _ _ _
      (fun γ _ => Va3FiniteGaloisBase.genericBaseChangeAction_toHom_fst _ xK γ)
  sourceEP := by
    refine Va3FiniteGaloisBase.sourceEP_of_coverEP _ ?_ ?_ hEP
    · have h := D.arithmeticBaseMap_cartesian
      simpa [Va3FiniteGaloisBase.sourceBase, ICMBaseChange.ArithmeticBaseMap.comp,
        ICMBaseChange.IsCartesian, ICMBaseChange.ArithmeticBaseMap.id] using h
    · rw [hcover]
      refine ICMBaseChange.healthyRegularBaseChange_smooth _ ?_
      show Smooth ((ICMBaseChange.ArithmeticBaseMap.id _).baseMap ≫
        D.arithmeticBaseMap.baseMap)
      rw [ArithmeticBaseMap.id_baseMap, Category.id_comp]
      exact hsmooth

end VasiuICM
