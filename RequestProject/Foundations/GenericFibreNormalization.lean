import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.SchemeNormalization

/-! Generic-fibre pullbacks and smooth relative normalization, independent of
Shimura transfer interfaces. Proofs are the same geometric constructions as
the earlier transfer-base lemmas, kept here to avoid loading unrelated
arithmetic production objects while checking inverse-limit geometry. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.GenericFibreNormalization

/-- The generic point of an affine arithmetic base is quasi-compact. -/
theorem genericInclusion_quasiCompact (O : Type) [CommRing O] :
    QuasiCompact (ICMGeometry.genericInclusion O) := by
  change QuasiCompact (SchemeNormalization.specGenericMorphism O (FractionRing O))
  exact (SchemeNormalization.affineData O (FractionRing O)).quasiCompact

/-- The generic point of an affine arithmetic base is quasi-separated. -/
theorem genericInclusion_quasiSeparated (O : Type) [CommRing O] :
    QuasiSeparated (ICMGeometry.genericInclusion O) := by
  change QuasiSeparated (SchemeNormalization.specGenericMorphism O (FractionRing O))
  exact (SchemeNormalization.affineData O (FractionRing O)).quasiSeparated


/-- Generic-fibre functoriality is the actual pullback of the original
morphism along the generic-point inclusion. -/
theorem isPullback_genericFibreMap
    {O : Type} [CommRing O] {M N : Scheme.{0}}
    {fM : M ⟶ ICMGeometry.baseScheme O}
    {fN : N ⟶ ICMGeometry.baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) :
    IsPullback (ICMGeometry.genericFibreMap v hv)
      (ICMGeometry.genericFibreProj fM)
      (ICMGeometry.genericFibreProj fN) v := by
  have htarget : IsPullback (ICMGeometry.genericFibreProj fN)
      (ICMGeometry.genericFibreStruct fN) fN
      (ICMGeometry.genericInclusion O) := IsPullback.of_hasPullback _ _
  have hsource : IsPullback (ICMGeometry.genericFibreProj fM)
      (ICMGeometry.genericFibreMap v hv ≫
        ICMGeometry.genericFibreStruct fN)
      (v ≫ fN) (ICMGeometry.genericInclusion O) := by
    have h := IsPullback.of_hasPullback fM (ICMGeometry.genericInclusion O)
    rwa [ICMGeometry.genericFibreMap_struct, hv]
  exact (IsPullback.of_bot hsource
    (by rw [ICMGeometry.genericFibreMap_proj]) htarget).flip


attribute [local instance] genericInclusion_quasiCompact genericInclusion_quasiSeparated

/-- An integrally closed domain is its own normalization in its generic point. -/
theorem genericInclusion_isNormalization_id (O : Type) [CommRing O] [IsDomain O]
    [IsIntegrallyClosed O] :
    SchemeNormalization.IsNormalizationOfIn (ICMGeometry.genericInclusion O)
      (𝟙 (ICMGeometry.baseScheme O)) := by
  letI : Algebra O (FractionRing O) := OreLocalization.instAlgebra
  letI : IsFractionRing O (FractionRing O) :=
    Localization.isLocalization (R := O) (M := nonZeroDivisors O)
  exact SchemeNormalization.isNormalizationOfIn_id_of_isIntegrallyClosed
    O (FractionRing O)

/-- A smooth model over an integrally closed domain is its own relative
normalization in its generic fibre.  This is smooth base change of the fact
that `Spec O` is normal in `Spec Frac(O)`, transported across pullback
symmetry. -/
theorem smooth_genericFibreProj_isNormalization_id
    {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    {M : Scheme.{0}} (q : M ⟶ ICMGeometry.baseScheme O)
    (hq : Smooth q) :
    letI : QuasiCompact (ICMGeometry.genericFibreProj q) := by
      change QuasiCompact (Limits.pullback.fst q
        (ICMGeometry.genericInclusion O))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj q) := by
      change QuasiSeparated (Limits.pullback.fst q
        (ICMGeometry.genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj q) (𝟙 M) := by
  let i := ICMGeometry.genericInclusion O
  letI : QuasiCompact i := genericInclusion_quasiCompact O
  letI : QuasiSeparated i := genericInclusion_quasiSeparated O
  obtain ⟨e, he⟩ := genericInclusion_isNormalization_id O
  change e.hom ≫ i.fromNormalization = 𝟙 _ at he
  have hfrom : i.fromNormalization = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [he]
    simp
  letI : IsIso i.fromNormalization := hfrom ▸ inferInstance
  letI : Smooth q := hq
  let j' := Limits.pullback.snd i q
  let c := i.normalizationPullback q
  let d := c ≫ Limits.pullback.snd i.fromNormalization q
  haveI : IsIso d := by
    dsimp only [d, c]
    infer_instance
  have hj' : SchemeNormalization.IsNormalizationOfIn j' (𝟙 M) := by
    refine ⟨(asIso d).symm, ?_⟩
    change inv d ≫ j'.fromNormalization = 𝟙 M
    rw [← Scheme.Hom.normalizationPullback_snd i q]
    change inv d ≫ d = 𝟙 M
    simp
  let s := Limits.pullbackSymmetry q i
  have hs : s.hom ≫ j' = ICMGeometry.genericFibreProj q := by
    exact Limits.pullbackSymmetry_hom_comp_snd q i
  convert SchemeNormalization.IsNormalizationOfIn.generic_precompose_iso
    j' hj' s using 1
  -- (Mathlib v4.31.0) `convert` may leave the morphism goal after a type goal.
  all_goals first | exact hs.symm | rfl


end VasiuICM.GenericFibreNormalization

#print axioms VasiuICM.GenericFibreNormalization.isPullback_genericFibreMap
#print axioms VasiuICM.GenericFibreNormalization.genericInclusion_isNormalization_id
#print axioms VasiuICM.GenericFibreNormalization.smooth_genericFibreProj_isNormalization_id
