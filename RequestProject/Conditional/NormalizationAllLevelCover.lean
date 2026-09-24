import RequestProject.Conditional.NormalizationLifting
import RequestProject.Conditional.AllLevelCoverWithEP

/-!
# All-level covers with the extension property ascend to relative normalizations

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 2), 3): the extension property belongs to the all-level
  object `𝓜`, a pro-étale cover of the finite level `M = 𝓜/H`.
* `Va3_src/Va3_2003.tex`, 3.2.3.1 5): the extension property passes to normalizations in
  generic objects.
* `GST_src/ST.tex`, §8.2.3: the Hodge-cover model `M₁` is the normalization of `M` in
  `Sh(G₁,X₁)/H_{1p}`.

The corrected finite-level predicate (`ICMGeometry.AllLevelCoverWithEP`) asks for an
all-level object `𝓜 → M` with the extension property.  If `ν : M₁ → M` is a relative
normalization, this module produces the all-level object over `M₁`: the base change
`M₁ ×_M 𝓜 → M₁`.  It is pro-étale because pro-étale covers are stable under base change
(`ProEtale.IsVasiuProEtaleCover.of_isPullback`), and it has the extension property: a test
morphism extends into `𝓜` by the extension property of `𝓜`, and into `M₁` by lifting through
the normalization (`NormalizationLifting.existsUnique_lift_fromNormalization`), for any test
class whose members are integrally closed in their generic fibres.

So the corrected predicate of a normalization follows from that of its ambient model; no
extension property of a finite level is used.

## Contents (no `sorry`, no new axioms)

* `hasExtensionProperty_pullback_normalization` — `M₁ ×_M 𝓜` has the extension property
  when `𝓜` has.
* `AllLevelCoverWithEP.ofNormalization`, `hasAllLevelCoverWithEP_of_isNormalizationOfIn` —
  the all-level cover of a normalization.
-/

noncomputable section

namespace VasiuICM
namespace NormalizationLifting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ICMGeometry SchemeNormalization

universe u

variable {O : Type u} [CommRing O]

/-- **The extension property ascends along base change by a normalization.**  Let
`ν : M₁ ⟶ M` be a normalization of `M` in `g`, and `π : 𝓜 ⟶ M` any morphism such that
`𝓜 ⟶ Spec O` has the extension property.  Then so does `M₁ ×_M 𝓜 ⟶ Spec O`, for a
generically normal test class. -/
theorem hasExtensionProperty_pullback_normalization {T : HealthyRegularTestClass O}
    (hT : IsGenericallyNormalTestClass T) {G M M₁ 𝓜 : Scheme.{u}} (g : G ⟶ M)
    [QuasiCompact g] [QuasiSeparated g] {ν : M₁ ⟶ M} (hν : IsNormalizationOfIn g ν)
    {fM : M ⟶ baseScheme O} (π : 𝓜 ⟶ M) (h𝓜 : HasExtensionProperty T (π ≫ fM)) :
    HasExtensionProperty T (pullback.fst ν π ≫ ν ≫ fM) := by
  obtain ⟨e, he⟩ := hν
  have hsq : pullback.snd ν π ≫ π ≫ fM = pullback.fst ν π ≫ ν ≫ fM := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  intro Y fY hY u hu
  haveI := hT fY hY
  -- The `𝓜`-component extends by the extension property of `𝓜`.
  let u𝓜 := u ≫ genericFibreMap (pullback.snd ν π) hsq
  have hu𝓜 : u𝓜 ≫ genericFibreStruct (π ≫ fM) = genericFibreStruct fY := by
    simp [u𝓜, hu]
  obtain ⟨v𝓜, hv𝓜, hv𝓜u⟩ := h𝓜.exists_extension fY hY u𝓜 hu𝓜
  have hproj𝓜 : genericFibreProj fY ≫ v𝓜 = u𝓜 ≫ genericFibreProj (π ≫ fM) := by
    rw [← hv𝓜u, genericFibreMap_proj]
  -- The `M₁`-component lifts through the normalization.
  let u₁ : genericFibre fY ⟶ g.normalization :=
    u ≫ genericFibreProj (pullback.fst ν π ≫ ν ≫ fM) ≫ pullback.fst ν π ≫ e.hom
  have hu₁ : u₁ ≫ g.fromNormalization = genericFibreProj fY ≫ v𝓜 ≫ π := by
    simp only [u₁, Category.assoc, he]
    rw [pullback.condition, ← Category.assoc (genericFibreProj fY), hproj𝓜]
    simp [u𝓜]
  obtain ⟨w₁, ⟨hw₁, hjw₁⟩, huniq₁⟩ :=
    existsUnique_lift_fromNormalization g (genericFibreProj fY) (v𝓜 ≫ π) u₁ hu₁
  have hv₁ : (w₁ ≫ e.inv) ≫ ν = v𝓜 ≫ π := by
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, hw₁]
  let vP : Y ⟶ pullback ν π := pullback.lift (w₁ ≫ e.inv) v𝓜 hv₁
  have hvP : vP ≫ pullback.fst ν π ≫ ν ≫ fM = fY := by
    rw [← hsq]
    simp [vP, hv𝓜]
  refine ⟨⟨vP, hvP⟩, ?_, ?_⟩
  · apply genericFibre_hom_ext
    · rw [genericFibreMap_proj]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hjw₁]
        simp [u₁]
      · rw [Category.assoc, pullback.lift_snd, hproj𝓜]
        simp [u𝓜]
    · rw [genericFibreMap_struct, hu]
  · rintro ⟨z, hz⟩ hzu
    apply Subtype.ext
    change z = vP
    have hz𝓜 : z ≫ pullback.snd ν π = v𝓜 := by
      have hz' : (z ≫ pullback.snd ν π) ≫ π ≫ fM = fY := by
        rw [Category.assoc, hsq, hz]
      refine h𝓜.hom_ext hY hz' hv𝓜 ?_
      rw [genericFibreMap_comp z hz (pullback.snd ν π) hsq, hzu, hv𝓜u]
    have hz₁ : z ≫ pullback.fst ν π ≫ e.hom = w₁ := by
      apply huniq₁
      constructor
      · rw [Category.assoc, Category.assoc, he, pullback.condition, ← Category.assoc, hz𝓜]
      · rw [← Category.assoc, ← genericFibreMap_proj z hz, hzu]
        simp [u₁]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hz₁]
      simp
    · rw [pullback.lift_snd, hz𝓜]

/-- **The all-level cover of a normalization.**  An all-level object `𝓜 → M` with the
extension property induces one over any relative normalization `ν : M₁ → M`: the base change
`M₁ ×_M 𝓜 → M₁`. -/
def AllLevelCoverWithEP.ofNormalization {T : HealthyRegularTestClass O}
    (hT : IsGenericallyNormalTestClass T) {G M M₁ : Scheme.{u}} (g : G ⟶ M)
    [QuasiCompact g] [QuasiSeparated g] {ν : M₁ ⟶ M} (hν : IsNormalizationOfIn g ν)
    {fM : M ⟶ baseScheme O} (C : AllLevelCoverWithEP T fM) :
    AllLevelCoverWithEP T (ν ≫ fM) where
  carrier := pullback ν C.proj
  proj := pullback.fst ν C.proj
  proj_proEtale :=
    ProEtale.IsVasiuProEtaleCover.of_isPullback (IsPullback.of_hasPullback ν C.proj).flip
      C.proj_proEtale
  extensionProperty :=
    hasExtensionProperty_pullback_normalization hT g hν C.proj C.extensionProperty

/-- **The corrected predicate ascends to relative normalizations**: if the finite model `M`
has an all-level cover with the extension property, so does every normalization of `M` in a
generic object, for a generically normal test class. -/
theorem hasAllLevelCoverWithEP_of_isNormalizationOfIn {T : HealthyRegularTestClass O}
    (hT : IsGenericallyNormalTestClass T) {G M M₁ : Scheme.{u}} (g : G ⟶ M)
    [QuasiCompact g] [QuasiSeparated g] {ν : M₁ ⟶ M} (hν : IsNormalizationOfIn g ν)
    {fM : M ⟶ baseScheme O} {f₁ : M₁ ⟶ baseScheme O} (hf₁ : ν ≫ fM = f₁)
    (h : HasAllLevelCoverWithEP T fM) : HasAllLevelCoverWithEP T f₁ := by
  obtain ⟨C⟩ := h
  subst hf₁
  exact ⟨AllLevelCoverWithEP.ofNormalization hT g hν C⟩

end NormalizationLifting
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.NormalizationLifting.hasExtensionProperty_pullback_normalization
#print axioms VasiuICM.NormalizationLifting.hasAllLevelCoverWithEP_of_isNormalizationOfIn
