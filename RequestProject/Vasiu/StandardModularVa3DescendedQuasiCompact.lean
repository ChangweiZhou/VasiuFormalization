import RequestProject.Vasiu.StandardModularVa3DescendedCoverIdentification
import RequestProject.Vasiu.StandardModularVa3AmbientQuasiCompact
import RequestProject.Foundations.QuasiCompactRightCancel

/-!
# Va3 6.2.3's quasi-compactness clause for `𝒞_p` is exactly quasi-compactness
of the ambient model `𝓜`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the quasi-compactness clause required of
  the Mumford-descended component `𝒞_p ⟶ Spec O_(v₂)`.  At the actual modular
  production index this is the wiring input
  `StandardModularActualProduction.ActualModularProductionInput.Va3WiringInputs.hqc`.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover model `𝓜₁` and the integral,
  étale, surjective morphism `ν₁ : 𝓜₁ ⟶ 𝓜`; the descended morphism
  `𝒞_p ⟶ 𝓜_{O_(v₂)}` has the same three properties
  (`descendedToAmbient_integral`, `etale_descendedToAmbient`,
  `surjective_descendedToAmbient`).

## What is proved here (no `sorry`, no new axioms)

The clause Va3 6.2.3 asks about the *component* is shown to be a property of
the *ambient model* alone, in both directions:

The forward implications — `quasiCompact_descendedToAmbient`,
`quasiCompact_baseModelOverTargetPrime` and
`quasiCompact_descendedComponent_of_baseModel`, which together derive Va3
6.2.3's clause from quasi-compactness of `𝓜 ⟶ Spec O_(v)` — are in
`RequestProject/Vasiu/StandardModularVa3AmbientQuasiCompact.lean`.  Here:

* `quasiCompact_baseModelOverTargetPrime_of_descendedComponent` — conversely
  `hqc` implies quasi-compactness of `𝓜_{O_(v₂)} ⟶ Spec O_(v₂)`, since the
  descended morphism is surjective (right cancellation,
  `VasiuICM.quasiCompact_of_surjective_comp`);
* `quasiCompact_descendedComponent_iff` — the resulting equivalence;
* `quasiCompact_baseModel_of_baseModelOverTargetPrime` and
  `quasiCompact_descendedComponent_iff_baseModel` — the same equivalence stated
  for the ambient model `𝓜 ⟶ Spec O_(v)` itself, the arithmetic base morphism
  being affine and surjective.

So nothing about the selected component, its Galois descent, or the choice of
base-change compatibility enters the clause: `hqc` holds if and only if the
ambient model of [Va3, 3.2.3] is quasi-compact over its local base.  This
module does not prove that ambient quasi-compactness, which at infinite
prime-to-`p` level is not available from the integral-canonical-model
predicate; it isolates it as the sole content of the clause.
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
open StandardModularActualCoverNormalization
open StandardModularVa3GenericBoundaryComponent
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The converse**: Va3 6.2.3's quasi-compactness clause for `𝒞_p` forces the
ambient model `𝓜_{O_(v₂)}` to be quasi-compact over `Spec O_(v₂)`.

The descended morphism `𝒞_p ⟶ 𝓜_{O_(v₂)}` is surjective ([Va3, 6.1.2]
transported in `surjective_descendedToAmbient`), and quasi-compactness right
cancels along a surjection of sources
(`VasiuICM.quasiCompact_of_surjective_comp`). -/
theorem quasiCompact_baseModelOverTargetPrime_of_descendedComponent
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (hqc : QuasiCompact
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism) :
    QuasiCompact M.transferData.baseModelOverTargetPrime.structureMorphism := by
  refine quasiCompact_of_surjective_comp
    ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K)
    M.transferData.baseModelOverTargetPrime.structureMorphism
    (M.surjective_descendedToAmbient K).1 ?_
  rw [(M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient_over
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K]
  exact hqc

omit [Fact p.Prime] in
/-- **Quasi-compactness of the ambient model also descends from the target
reflex prime.**  The arithmetic base morphism `Spec O_(v₂) ⟶ Spec O_(v)` is
affine and surjective, hence so is its base change
`𝓜_{O_(v₂)} ⟶ 𝓜`; right cancellation of quasi-compactness along that
surjection turns quasi-compactness of `𝓜_{O_(v₂)} ⟶ Spec O_(v₂)` back into
quasi-compactness of `𝓜 ⟶ Spec O_(v)`. -/
theorem quasiCompact_baseModel_of_baseModelOverTargetPrime
    (h : QuasiCompact M.transferData.baseModelOverTargetPrime.structureMorphism) :
    QuasiCompact M.baseModel.structureMorphism := by
  letI : QuasiCompact (Limits.pullback.snd M.transferData.baseModel.structureMorphism
      (Spec.map (CommRingCat.ofHom M.transferData.localizationHom))) := h
  letI : Surjective (Spec.map (CommRingCat.ofHom M.transferData.localizationHom)) :=
    M.transferData.arithmeticBaseMap_surjective
  letI : QuasiCompact (Spec.map (CommRingCat.ofHom M.transferData.localizationHom)) :=
    M.transferData.arithmeticBaseMap_quasiCompact
  letI hfst : Surjective (Limits.pullback.fst M.transferData.baseModel.structureMorphism
      (Spec.map (CommRingCat.ofHom M.transferData.localizationHom))) := inferInstance
  refine quasiCompact_of_surjective_comp
    (Limits.pullback.fst M.transferData.baseModel.structureMorphism
      (Spec.map (CommRingCat.ofHom M.transferData.localizationHom)))
    M.baseModel.structureMorphism hfst.1 ?_
  show QuasiCompact (Limits.pullback.fst M.transferData.baseModel.structureMorphism
      (Spec.map (CommRingCat.ofHom M.transferData.localizationHom)) ≫
    M.transferData.baseModel.structureMorphism)
  rw [Limits.pullback.condition]
  infer_instance

/-- **Va3 6.2.3's quasi-compactness clause is exactly ambient
quasi-compactness.**  The component, its Galois descent and the chosen
base-change compatibility play no role. -/
theorem quasiCompact_descendedComponent_iff
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    QuasiCompact
        (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism ↔
      QuasiCompact M.transferData.baseModelOverTargetPrime.structureMorphism := by
  constructor
  · exact M.quasiCompact_baseModelOverTargetPrime_of_descendedComponent K
  · intro h
    haveI := M.quasiCompact_descendedToAmbient K
    haveI := h
    rw [← (M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient_over
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K]
    infer_instance

/-- **Va3 6.2.3's quasi-compactness clause for `𝒞_p` holds if and only if Va3's
ambient integral canonical model `𝓜` is quasi-compact over `Spec O_(v)`.**

Informal source: [Va3, Lemma 6.2.3], quasi-compactness clause, combined with
[Va3, 6.1.2] and [Va3, 3.2.3].  This is the exact content of the clause at the
actual modular production index. -/
theorem quasiCompact_descendedComponent_iff_baseModel
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    QuasiCompact
        (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism ↔
      QuasiCompact M.baseModel.structureMorphism :=
  (M.quasiCompact_descendedComponent_iff K).trans
    ⟨M.quasiCompact_baseModel_of_baseModelOverTargetPrime,
      M.quasiCompact_baseModelOverTargetPrime⟩

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_descendedComponent_of_baseModel
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_descendedComponent_iff
