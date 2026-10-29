import RequestProject.Vasiu.StandardModularVa3BaseChangeCompatibility

/-!
# Va3 6.2.3's quasi-compactness clause for `𝒞_p` follows from quasi-compactness
of the ambient model `𝓜`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the quasi-compactness clause required of
  the Mumford-descended component `𝒞_p ⟶ Spec O_(v₂)`.
* `Va3_src/Va3_2003.tex`, 6.1.2 and §2.4: the descended morphism
  `𝒞_p ⟶ 𝓜_{O_(v₂)}` is integral (pro-finite).
* `Va3_src/Va3_2003.tex`, 3.2.3: the ambient integral canonical model
  `𝓜 ⟶ Spec O_(v)` and its base change to the target reflex prime.

## Contents (no `sorry`, no new axioms)

* `quasiCompact_descendedToAmbient` — the descended morphism is quasi-compact,
  being integral, hence affine;
* `quasiCompact_baseModelOverTargetPrime` — quasi-compactness of
  `𝓜 ⟶ Spec O_(v)` is inherited by the base change
  `𝓜_{O_(v₂)} ⟶ Spec O_(v₂)`;
* `quasiCompact_descendedComponent_of_baseModel` — consequently Va3 6.2.3's
  quasi-compactness clause for the descended component holds as soon as the
  ambient model is quasi-compact over its local base.

The converse implications, which show that the clause carries no information
beyond ambient quasi-compactness, are in
`RequestProject/Vasiu/StandardModularVa3DescendedQuasiCompact.lean`; they use
surjectivity of the descended morphism, which is proved further downstream.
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
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The descended morphism `𝒞_p ⟶ 𝓜_{O_(v₂)}` is quasi-compact.**

Informal source: [Va3, Lemma 6.2.3] together with [Va3, §2.4] — the descended
morphism is integral (pro-finite), hence affine, hence quasi-compact. -/
theorem quasiCompact_descendedToAmbient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    QuasiCompact ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K) := by
  haveI := (M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient_integral
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
  infer_instance

omit [Fact p.Prime] in
/-- **Quasi-compactness of the ambient model passes to the target reflex
prime.**  `𝓜_{O_(v₂)}` is the actual base change of Va3's ambient integral
canonical model `𝓜 ⟶ Spec O_(v)` ([Va3, 3.2.3]), and quasi-compact morphisms
are stable under arbitrary base change. -/
theorem quasiCompact_baseModelOverTargetPrime
    (hbase : QuasiCompact M.baseModel.structureMorphism) :
    QuasiCompact M.transferData.baseModelOverTargetPrime.structureMorphism := by
  letI : QuasiCompact M.transferData.baseModel.structureMorphism := hbase
  change QuasiCompact (Limits.pullback.snd M.transferData.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom M.transferData.localizationHom)))
  infer_instance

/-- **Va3 6.2.3's quasi-compactness clause for `𝒞_p`, from the ambient model.**

Informal source: [Va3, Lemma 6.2.3].  The structure morphism of the descended
component factors as the descended morphism `𝒞_p ⟶ 𝓜_{O_(v₂)}` followed by the
structure morphism of the ambient model
(`Va3EffectiveGaloisComponentDescent.descendedToAmbient_over`); the first is
quasi-compact because it is integral, the second because quasi-compactness is
stable under the base change `O_(v) → O_(v₂)`. -/
theorem quasiCompact_descendedComponent_of_baseModel
    (hbase : QuasiCompact M.baseModel.structureMorphism)
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    QuasiCompact
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism := by
  haveI := M.quasiCompact_descendedToAmbient K
  haveI := M.quasiCompact_baseModelOverTargetPrime hbase
  rw [← (M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient_over
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K]
  infer_instance

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_descendedComponent_of_baseModel
