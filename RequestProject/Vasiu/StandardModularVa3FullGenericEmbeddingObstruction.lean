import RequestProject.Vasiu.StandardModularVa3FullProducer
import RequestProject.Conditional.Va3CompactLevelEmbeddingObstruction

/-!
# Va3 6.2.3's field `G` at the corrected compact quotient: the exact mismatch

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
  compact level).
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement; the comparison
  morphism of the modular production index is the degree-two quotient of the
  fine level-three cover by its deck involution.
* `Va3_src/Va3_2003.tex`, §3.2.3(1) and §2.4: the prime-to-`p` Hecke action and
  the equivariance carried by the field `P`.

## What is settled here

The fields `H`, `R`, `P` were rebuilt over the actual ambient group
`G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` with its actual prime-to-`p` Hecke action and its
actual compact open subgroup `𝒽₀ = toricTargetPrimeToPFiniteAdelicLevel p hp 3`
(`StandardModularVa3FullHeckeStabilizer`, `StandardModularVa3FullCompactQuotient`,
`StandardModularVa3FullFiniteAdelicMap`).  This module asks whether Va3 3.2.14
— the field `G` — can be obtained from that corrected quotient.

**It cannot, and the obstruction is exactly the deck class.**  At the chosen
level the determinant character `χ` is trivial on `𝒽₀`, so the compact
quotient removes nothing (`va3RFull_proj_isIso_of_chi_trivial`), while the
ambient integral model of the field `P` is the *adjoint* model, on which the
deck class acts trivially.  The generic comparison is then a degree-two
quotient: it coequalizes a non-identity automorphism of the target generic
Shimura variety, hence it is not a monomorphism, hence the assembled
compact-level map is not an open immersion.  `va3GFull_isEmpty_of_deck` proves
this for **every** field `R` over the rebuilt `H` with invertible projection,
and `va3GFull_isEmpty` for the constructed `va3RFull`.

The two hypotheses are the honest source data of that situation:

* `hg : chi g ≠ 1` — `g` is a deck class of the degree-two cover-to-adjoint
  quotient of Va3 §3.2.7(2);
* `hbase` — the image of `g` acts trivially on the generic fibre of the ambient
  integral model, i.e. the ambient model is taken at a level containing that
  deck class.  This is exactly what makes the comparison a degree-two quotient
  rather than an immersion.

`va3FullHeckeBranchDichotomy` records the resulting fork, and
`va3FullHecke_not_hasNontrivialTransfer` records that in the same branch the
transfer output is still invertible, so the anti-vacuity condition cannot be
met at this level either: a production level whose compact open subgroup
*contains* the deck class is required, and there `R.proj` is provably not
invertible (`va3RFull_dichotomy`).

No field type is weakened here: `Va3CompactLevelGenericClosedEmbedding` is
used exactly as stated in `Va3ComponentNormalization`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **Va3 6.2.3's field `G` is unobtainable from a compact quotient that
removes nothing, in the presence of a deck class.**

Informal source: Va3, Lemma 6.2.3, fields `G` and `P`, and §3.2.7(2).

For the field `H` rebuilt over the full ambient group `G₂(𝔸_f)`, take any field
`R` over it whose compact-quotient projection is invertible, and any field `P`.
If some ambient element `g` has nontrivial level-three determinant character
(so it acts on the target generic Shimura variety by the deck involution) while
its image acts trivially on the generic fibre of the ambient integral model
(so the ambient model is the adjoint model of Va3 §3.2.7(2)), then Va3 3.2.14
at that compact level has **no** witness. -/
theorem va3GFull_isEmpty_of_deck
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd))
    [IsIso R.quotient.proj]
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd))
    (g : FullAmbientGroup) (hg : chi g ≠ 1)
    (hbase : P.baseGenericAction (P.finiteAdelicMap g) = 1) :
    IsEmpty (Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP) :=
  Va3EffectiveGaloisComponentDescent.isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
    (M.va3EffectiveGaloisComponentDescentQ K)
    (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) R P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP g
    (M.targetFullAmbientAction_ne_one chi g hg) hbase

/-- **The same statement for the constructed field `R` of the corrected
quotient.**

Informal source: Va3, Lemma 6.2.3, fields `G`, `R`, `P`.

At the actual production level the determinant character is trivial on the
compact open subgroup (`hchi`), so the constructed `va3RFull` has identity
projection; the previous theorem then shows that Va3 3.2.14 has no witness at
this compact level. -/
theorem va3GFull_isEmpty (Y : Va3FullHeckeInputs M)
    (g : FullAmbientGroup) (hg : Y.chi g ≠ 1)
    (hbase : Y.baseAction (M.fullFiniteAdelicMap g) = 1) :
    IsEmpty (Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull Y.va3PFull
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP) := by
  haveI : IsIso (Y.va3RFull).quotient.proj :=
    M.va3RFull_proj_isIso_of_chi_trivial M.va3K Y.chi
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
      Y.hchi (M.descendedComponent_locallyOfFiniteType M.va3K) M.hqc
  exact M.va3GFull_isEmpty_of_deck M.va3K Y.chi
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
    Y.va3RFull Y.va3PFull g hg hbase

/-- **The transfer output of the corrected quotient is still invertible.**

Informal source: Va3, Lemma 6.2.3 and §3.2.7(3).

Even with `H`, `R`, `P` rebuilt over the full ambient group, at the principal
level-three compact open subgroup the projection of the target normalization
onto the compact level is an isomorphism, so `HasNontrivialTransfer` fails for
any package assembled by `va3SourceDataProducerFullHecke`.  Together with
`va3GFull_isEmpty` this says the level is too small in both respects: the
compact open subgroup must contain the deck class. -/
theorem va3FullHecke_not_hasNontrivialTransfer 
    (Y : Va3FullHeckeInputs M)
    (T : Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull)
    (Fpf : Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull)
    (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull Y.va3PFull
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull Y.va3PFull
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP G
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K
        Y.va3HFull Y.va3RFull
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p)) :
    ¬ (M.va3SourceDataProducerFullHecke Y T Fpf G V).HasNontrivialTransfer := by
  haveI : IsIso (Y.va3RFull).quotient.proj :=
    M.va3RFull_proj_isIso_of_chi_trivial M.va3K Y.chi
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
      Y.hchi (M.descendedComponent_locallyOfFiniteType M.va3K) M.hqc
  intro h
  exact h (targetNormalizationCompactQuotientProjection_isIso
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K M.va3Q
    Y.va3HFull Y.va3RFull Y.va3PFull
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP V Fpf)

/-- **The fork at the corrected quotient.**

Informal source: Va3, Lemma 6.2.3.

Exactly one of the two source-level situations obtains for the chosen compact
open subgroup `𝒽₀`, and each rules out one half of the component step:

* if the level-three determinant character is trivial on `𝒽₀` (which is what
  it does on the principal level-three subgroup) the compact quotient removes
  nothing, and then — in the presence of a deck class acting trivially on the
  ambient adjoint model — Va3 3.2.14 has no witness;
* if instead `𝒽₀` meets a nontrivial determinant class, then no field `R`
  whatsoever over the rebuilt `H` has invertible projection, so the transfer
  output is not invertible for the degenerate reason and the obstruction above
  does not apply.

The second branch is the one Va3 6.2.3 needs; reaching it requires a
production level whose compact open subgroup contains the deck class. -/
theorem va3FullHeckeBranchDichotomy
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd))
    (g : FullAmbientGroup) (hg : chi g ≠ 1)
    (hbase : P.baseGenericAction (P.finiteAdelicMap g) = 1) :
    (∀ R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
        M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd),
      IsIso R.quotient.proj →
        IsEmpty (Va3CompactLevelGenericClosedEmbedding
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
          (M.va3EffectiveGaloisComponentDescentQ K)
          (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) R P
          (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)) ∧
    ((⟨g, Subgroup.mem_top g⟩ :
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).stabilizer) ∈
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).compactOpen.toSubgroup →
      ∀ R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
        M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd),
        ¬ IsIso R.quotient.proj) := by
  constructor
  · intro R hR
    haveI := hR
    exact M.va3GFull_isEmpty_of_deck K chi htop hlc htd R P g hg hbase
  · intro hmem R
    exact M.va3RFull_proj_not_isIso_of_chi K chi htop hlc htd R g hg hmem

/-- **The transfer is nontrivial exactly in the other branch.**

Informal source: Va3, Lemma 6.2.3, and the anti-vacuity clause of the transfer
proposition.

If the chosen compact open subgroup of the rebuilt `H` does meet a nontrivial
level-three determinant class, then for every field `R` over it the projection
of the target normalization onto the compact level fails to be an isomorphism,
i.e. the assembled source data has nontrivial transfer.  This is the branch a
production level has to reach; at the principal level-three subgroup it is not
reached (`va3FullHecke_not_hasNontrivialTransfer`). -/
theorem va3FullHecke_transfer_not_isIso_of_chi
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd))
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP G hcompact
      hambient hp2)
    (Fpf : Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) R)
    (g : FullAmbientGroup) (hg : chi g ≠ 1)
    (hmem : (⟨g, Subgroup.mem_top g⟩ :
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).stabilizer) ∈
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).compactOpen.toSubgroup) :
    ¬ IsIso ((M.va3EffectiveGaloisComponentDescentQ K).targetNormalizationCompactQuotientProjection
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP V Fpf) :=
  Va3EffectiveGaloisComponentDescent.targetNormalizationCompactQuotientProjection_not_isIso
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
    (M.va3EffectiveGaloisComponentDescentQ K)
    (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) R P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP V Fpf
    (M.va3RFull_proj_not_isIso_of_chi K chi htop hlc htd R g hg hmem)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GFull_isEmpty_of_deck
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GFull_isEmpty
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3FullHecke_not_hasNontrivialTransfer
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3FullHeckeBranchDichotomy
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3FullHecke_transfer_not_isIso_of_chi
