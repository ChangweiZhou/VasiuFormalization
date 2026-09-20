import RequestProject.Vasiu.StandardModularVa3TargetStabilizer

/-!
# Va3 6.2.3's field `R` at the actual modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: after the component stabilizer `𝒽` and
  its compact open subgroup `𝒽₀` are chosen, Vasiu forms the quotient of the
  selected integral component by `𝒽₀` and uses that this quotient is smooth of
  finite type over the target reflex ring, the projection being a pro-etale
  (Deligne-continuous) cover.
* `Va3_src/Va3_2003.tex`, §3.2.3(1): the extension-property argument which
  propagates a generic Hecke automorphism to the integral model; it is what
  makes the integral stabilizer action of `𝒽` the unique extension of its
  generic action.
* `Va3_src/Va3_2003.tex`, Lemma 3.3.2: the component transitivity statement
  already carried by the field `H`.

## What is constructed

`ActualModularProductionInput.va3TargetComponentCompactQuotientDataR` is
**Va3 6.2.3's field `R`** at the actual modular production datum.  No new
quotient carrier is introduced: the quotient is the project's own finite-level
quotient `FiniteLevel.quotientOfTrivialAction` of the *actual* Mumford-descended
component `C_p` by the *actual* compact open subgroup `𝒽₀` carried by the field
`H`, together with the project's own pro-etale-cover realization.

The input making this an actual (not invented) quotient is the theorem
`va3H_descendedStabilizerAction_eq_one`: at the exact production level the
compact open level `𝒽₀` acts trivially on `C_p`.  This is *proved*, not assumed:
the ambient component action is the actual class-set translation action, the
class set is a singleton at this level, so the generic action of `𝒽` is the
identity, and the extension property (§3.2.3(1)) propagates that identity to the
integral model, by the new lemma
`ICMGeometry.extendGenericAction_eq_one`.

The two remaining arguments are the finite-type clause of Va3 6.2.3 for the
descended component (`LocallyOfFiniteType` and `QuasiCompact` of its structure
morphism); smoothness is already the proved theorem
`Va3EffectiveGaloisComponentDescent.descendedComponent_smooth`.
-/

universe u v

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

variable {O : Type u} [CommRing O]
  (T : HealthyRegularTestClass O) {M : Scheme.{u}}
  (f : M ⟶ baseScheme O) (hsm : Smooth f)
  (hep : HasExtensionProperty T f)
  {Gamma : Type v} [Group Gamma]
  (rho : FiniteLevel.HeckeAction Gamma (genericFibreStruct f))

/-- **An element acting trivially on the generic fibre acts trivially on the
integral model.**  This is the uniqueness half of the extension property of
[Va3, §3.2.3(1)]: the identity of `M` is an extension of the identity of the
generic fibre, so it is *the* extension. -/
theorem extendGenericAction_eq_one (gamma : Gamma) (h : rho gamma = 1) :
    extendGenericAction T f hsm hep rho gamma = 1 := by
  apply FiniteLevel.AutOver.toHom_injective
  show (extendedActionMap T f hsm hep rho gamma).1 = 𝟙 M
  apply hep.hom_ext (T.healthy_of_smooth f hsm)
    (extendedActionMap T f hsm hep rho gamma).2 (Category.id_comp f)
  rw [extendedActionMap_generic, h, genericFibreMap_id]
  simp

end ICMGeometry

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The component stabilizer acts trivially on the descended integral
component `C_p`** at the exact production level.

Informal source: Va3 6.2.3 together with §3.2.3(1).  The generic action of `𝒽`
is the identity because the actual class set `ℚ^× \ 𝔸_f^× / H^{tor}` is a
singleton at this level, and the extension property propagates that identity
uniquely to the integral model. -/
theorem va3H_descendedStabilizerAction_eq_one
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataH htop hlc htd).stabilizer) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataH htop hlc htd) gamma = 1 := by
  have hgen :
      (M.va3EffectiveGaloisComponentDescentQ K).descendedGenericStabilizerAction
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
          (M.va3TargetComponentStabilizerDataH htop hlc htd) gamma = 1 := by
    apply FiniteLevel.AutOver.toHom_injective
    rw [Va3EffectiveGaloisComponentDescent.descendedGenericStabilizerAction_toHom]
    simp [M.va3H_genericAction_eq_one htop hlc htd gamma]
  exact ICMGeometry.extendGenericAction_eq_one _ _ _ _ _ gamma hgen

/-- **Va3 Lemma 6.2.3's field `R` at the actual modular production datum.**

Informal source: Va3, Lemma 6.2.3 — the quotient of the selected integral
component by the compact open subgroup `𝒽₀`, its Deligne-continuity (pro-etale
cover) and its smoothness and finite type over the target reflex ring.

* `quotient` is the project's own finite-level quotient of the *actual*
  Mumford-descended component `C_p` by the *actual* compact open subgroup
  `𝒽₀ ⊆ 𝒽` carried by the constructed field `H`; it is legitimate because the
  level acts trivially there, which is the proved theorem
  `va3H_descendedStabilizerAction_eq_one` and not an assumption.
* `realization` is the project's own pro-etale-cover realization of the
  resulting projection.
* `quotient_smooth` is the already proved smoothness of `C_p`.

The two arguments are the finite-type clause of Va3 6.2.3 for the descended
component. -/
def va3TargetComponentCompactQuotientDataR
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (hft : LocallyOfFiniteType
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism)
    (hqc : QuasiCompact
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism) :
    Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataH htop hlc htd) where
  quotient :=
    FiniteLevel.quotientOfTrivialAction _ _ fun gamma _ => by
      rw [M.va3H_descendedStabilizerAction_eq_one K htop hlc htd gamma]
      rfl
  realization := (ProEtale.isVasiuProEtaleCover_id _).some
  quotient_smooth := by
    rw [FiniteLevel.quotientOfTrivialAction_structMor]
    exact (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent_smooth
      (M.va3SourceIntegralComponentI.galoisComponentDescentDatum M.va3SourceExtensionDataA K)
  quotient_locallyOfFiniteType := by
    rw [FiniteLevel.quotientOfTrivialAction_structMor]
    exact hft
  quotient_quasiCompact := by
    rw [FiniteLevel.quotientOfTrivialAction_structMor]
    exact hqc

/-- **The actual compact-quotient projection is an isomorphism.**

Informal source: Va3, Lemma 6.2.3 — the quotient of `C_p` by the compact open
subgroup `𝒽₀`.  At the exact production level `𝒽₀` acts trivially on `C_p`
(`va3H_descendedStabilizerAction_eq_one`), so the project's finite-level
quotient of `C_p` by `𝒽₀` is `C_p` itself and the projection is the identity.
This is the constant case of the compact-open tower: the single stage is finite
étale. -/
theorem va3TargetComponentCompactQuotientDataR_proj_isIso
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (hft : LocallyOfFiniteType
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism)
    (hqc : QuasiCompact
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism) :
    IsIso (M.va3TargetComponentCompactQuotientDataR K htop hlc htd hft hqc).quotient.proj := by
  show IsIso (𝟙 _)
  infer_instance

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM
