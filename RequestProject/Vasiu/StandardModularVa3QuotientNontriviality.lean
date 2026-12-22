import RequestProject.Vasiu.StandardModularVa3FullHeckeStabilizer

/-!
# Nontrivial compact-open actions force nontrivial compact quotients

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: `𝒞_p` is a pro-étale cover of the
  smooth quasi-compact quotient `𝒞_p/𝒽₀`.
* `Va3_src/Va3_2003.tex`, §3.2.3(1): the extension property, which propagates a
  generic Hecke automorphism uniquely to the integral model.

## What is proved

Two general facts, and the consequence for Va3 6.2.3's field `R` at the actual
modular production index.

* `extendGenericAction_ne_one` — the extension property is faithful: if an
  element acts nontrivially on the generic fibre, its unique extension to the
  integral model is not the identity.  (The converse direction,
  `ICMGeometry.extendGenericAction_eq_one`, is what the rejected toric-only
  specialization used.)
* `finiteLevelQuotient_proj_not_isIso_of_action_ne_one` — **if one element of
  the compact open subgroup acts nontrivially, then the compact-quotient
  projection of *any* finite-level quotient by that subgroup fails to be an
  isomorphism.**  The quotient is then a genuine quotient, and Va3 6.2.3's
  transfer output is no longer invertible for the trivial reason exploited by
  the rejected specialization.
* `va3RFull_proj_not_isIso_of_chi` — the same statement at the actual modular
  production index for the field `H` rebuilt over the full ambient group
  `G₂(𝔸_f)`: as soon as the level-three determinant character is nontrivial
  somewhere on the chosen compact open subgroup, no compact-level quotient of
  the descended component by that subgroup has an invertible projection.

Together with
`StandardModularVa3FullHeckeStabilizer.…va3HFull_compactOpen_genericAction_eq_one_of_level`
this isolates exactly what has to be decided about the actual production
index: whether the compact open subgroup used for the quotient meets a
nontrivial determinant class.  For the *principal level-three* subgroup it does
not (the determinant of a matrix congruent to `1` modulo three is congruent to
`1`), so at that level the quotient does collapse — but for a source-level
reason about the actual group, not because the ambient group was replaced by a
torus.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

universe u v

variable {O : Type u} [CommRing O]
  (T : HealthyRegularTestClass O) {M : Scheme.{u}}
  (f : M ⟶ baseScheme O) (hsm : Smooth f)
  (hep : HasExtensionProperty T f)
  {Gamma : Type v} [Group Gamma]
  (rho : FiniteLevel.HeckeAction Gamma (genericFibreStruct f))

/-- **The extension property is faithful.**  An element acting nontrivially on
the generic fibre extends to a non-identity automorphism of the integral model:
by [Va3, §3.2.3(1)] the extension restricts to the given generic automorphism,
and the identity restricts to the identity. -/
theorem extendGenericAction_ne_one (gamma : Gamma) (h : rho gamma ≠ 1) :
    extendGenericAction T f hsm hep rho gamma ≠ 1 := by
  intro hone
  refine h ?_
  apply FiniteLevel.AutOver.toHom_injective
  have hgen := extendGenericAction_generic T f hsm hep rho gamma
  rw [hone] at hgen
  rw [← hgen]
  simp [genericFibreMap_id]

end ICMGeometry

namespace FiniteLevelQuotientNontriviality

open CategoryTheory AlgebraicGeometry

universe u v

variable {S M : Scheme.{u}} {f : M ⟶ S} {Gamma : Type v} [Group Gamma]
  {rho : FiniteLevel.HeckeAction Gamma f} {Hsub : Subgroup Gamma}

/-- **A nontrivially acting level has a nontrivial quotient.**

If some `γ ∈ 𝒽₀` acts on the model by a non-identity automorphism over the
base, then the projection of any finite-level quotient by `𝒽₀` is not an
isomorphism: the projection coequalizes `γ`, and an isomorphism is a
monomorphism, so invertibility would force `γ` to act as the identity.

This is the exact converse of the degeneracy exploited by the rejected
toric-only specialization of Va3 6.2.3's fields `H`, `R`, in which the level
acted trivially and the projection was literally the identity. -/
theorem finiteLevelQuotient_proj_not_isIso_of_action_ne_one
    (D : FiniteLevel.FiniteLevelQuotient rho Hsub)
    {gamma : Gamma} (hmem : gamma ∈ Hsub) (hne : rho gamma ≠ 1) :
    ¬ IsIso D.proj := by
  intro hiso
  refine hne ?_
  apply FiniteLevel.AutOver.toHom_injective
  have hinv := D.isQuotient.invariant gamma hmem
  haveI := hiso
  have h2 : (rho gamma).toHom ≫ D.proj = (𝟙 M) ≫ D.proj := by
    rw [hinv, Category.id_comp]
  have h3 := (cancel_mono D.proj).1 h2
  simpa using! h3

end FiniteLevelQuotientNontriviality

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The rebuilt component stabilizer acts nontrivially on the Mumford-descended
integral component `C_p`** wherever the level-three determinant character is
nontrivial: the generic action is nontrivial
(`va3HFull_genericAction_ne_one`) and the extension property is faithful. -/
theorem va3HFull_descendedStabilizerAction_ne_one
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (g : FullAmbientGroup) (hg : chi g ≠ 1) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd)
        ⟨g, Subgroup.mem_top g⟩ ≠ 1 := by
  refine ICMGeometry.extendGenericAction_ne_one _ _ _ _ _ _ ?_
  intro hone
  refine M.va3HFull_genericAction_ne_one chi htop hlc htd g hg ?_
  set cmp := (M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K with hcmp
  have h := Va3EffectiveGaloisComponentDescent.descendedGenericStabilizerAction_toHom
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
    (M.va3EffectiveGaloisComponentDescentQ K)
    (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd)
    ⟨g, Subgroup.mem_top g⟩
  rw [hone, FiniteLevel.AutOver.toHom_one] at h
  apply FiniteLevel.AutOver.toHom_injective
  rw [FiniteLevel.AutOver.toHom_one]
  have h2 := congrArg (fun z => cmp.inv ≫ z ≫ cmp.hom) h
  simp only [← hcmp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.id_comp,
    Category.comp_id] at h2
  exact h2.symm

/-- **Hostile consistency check: `R.proj` is not an isomorphism once the
compact open subgroup acts.**

At the actual modular production index, for the field `H` rebuilt over the full
ambient group `G₂(𝔸_f)`, if some element of the chosen compact open subgroup
`𝒽₀` has nontrivial level-three determinant character, then **no** field `R`
over that `H` can have an invertible compact-quotient projection.  In
particular the transfer output of Va3 6.2.3 is not invertible for the reason
that made `not_hasNontrivialTransfer` provable for the rejected toric-only
specialization. -/
theorem va3RFull_proj_not_isIso_of_chi
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd))
    (g : FullAmbientGroup) (hg : chi g ≠ 1)
    (hmem : (⟨g, Subgroup.mem_top g⟩ :
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).stabilizer) ∈
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).compactOpen.toSubgroup) :
    ¬ IsIso R.quotient.proj :=
  FiniteLevelQuotientNontriviality.finiteLevelQuotient_proj_not_isIso_of_action_ne_one
    R.quotient hmem
    (M.va3HFull_descendedStabilizerAction_ne_one K chi htop hlc htd g hg)

end ActualModularProductionInput

end StandardModularActualProduction
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.extendGenericAction_ne_one
#print axioms
  VasiuICM.FiniteLevelQuotientNontriviality.finiteLevelQuotient_proj_not_isIso_of_action_ne_one
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3RFull_proj_not_isIso_of_chi
