import RequestProject.Vasiu.PositiveDiagonalNativeTracePointReadback
import RequestProject.Vasiu.PositiveDiagonalNativeTraceGroupHom
import RequestProject.Vasiu.PositiveDiagonalPeriodNonzeroKernelTerms
import RequestProject.Vasiu.NativeCubicTraceOriginNeighborhood
import RequestProject.Vasiu.OriginalFieldFiniteFromIdentityComplement
import RequestProject.Vasiu.WeierstrassCubicOriginPreservingAffineRestriction
import RequestProject.Vasiu.DominantSmoothCurveFlat

/-! Finiteness/flatness/surjectivity of the same original trace morphism.
Nonclosed generic image is PRODUCED by two literal original complex sections:
the actual origin and a section mapping to a nonzero target half-period point.
No nonconstancy, generic-image, kernel cardinality, or isogeny premise is added. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic RationalExtension
local instance traceFiniteModelElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
local instance traceFiniteModelIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)
variable (g : projectiveScheme (model J) ⟶ projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)))
  (hover : g ≫ structureMorphism (model (positiveDiagonalPeriodHodge J d hd)) = structureMorphism (model J))
  (hg : nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd)
variable [hgroup : IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme (model J)).overObj ⟶
  (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj)]

include hover hg hgroup in
theorem positiveDiagonalNativeTrace_genericImage_not_closed :
    ¬ IsClosed ({g (_root_.genericPoint (projectiveScheme (model J)))} :
      Set (projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)))) := by
  let W := model J
  let V := model (positiveDiagonalPeriodHodge J d hd)
  let R := uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) ((1:ℂ)/2)
  have hR : R ≠ 0 := by
    simpa [R] using! positiveDiagonalPeriod_kernelPoint_ne_zero (positiveDiagonalPeriodHodge J d hd)
      2 (by decide) ⟨1,by decide⟩ (by decide)
  obtain ⟨Q,hQ⟩ := positiveDiagonalPeriodCurvePointHom_surjective J d hd R
  let q : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  apply generic_image_not_closed_of_separating_set g g.continuous
    ((affineChartInclusion V).opensRange : Set (projectiveScheme V))
    ((affinePointToSection W Q).val q) (yOriginSection W q)
  · have hsec := positiveDiagonalNativeTrace_point_readback J d hd g hover hg Q
    rw [hQ] at hsec
    have he := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ projectiveScheme V => f q) hsec
    change g ((affinePointToSection W Q).val q) = (affinePointToSection V R).val q at he
    rw [he]
    exact Scheme.Hom.mem_opensRange.mpr
      (nonzero_affinePointToSection_range V R hR ⟨q,rfl⟩)
  · have hsec : yOriginSection W ≫ g = yOriginSection V := by
      simpa only [map_zero,affinePointToSection_zero] using!
        positiveDiagonalNativeTrace_point_readback J d hd g hover hg 0
    have he := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ projectiveScheme V => f q) hsec
    change g (yOriginSection W q) = yOriginSection V q at he
    rw [he]
    intro hm
    exact (mem_affineChart_iff_not_mem_origin_range V (yOriginSection V q)).mp hm ⟨q,rfl⟩

include hover hg hgroup in
theorem positiveDiagonalNativeTrace_isFinite : IsFinite g := by
  letI : SmoothOfRelativeDimension 1 (structureMorphism (model J)) :=
    projectiveScheme_structure_smoothOfRelativeDimension (model J)
  letI : IsProper (structureMorphism (model J)) := structureMorphism_isProper (model J)
  letI : IsProper (structureMorphism (model (positiveDiagonalPeriodHodge J d hd))) :=
    structureMorphism_isProper _
  exact isFinite_of_proper_smoothCurve_over_base ℂ
    (structureMorphism (model J)) (structureMorphism (model (positiveDiagonalPeriodHodge J d hd)))
    g hover (positiveDiagonalNativeTrace_genericImage_not_closed J d hd g hover hg)

include hover hg hgroup in
theorem positiveDiagonalNativeTrace_surjective : Surjective g := by
  let V := model (positiveDiagonalPeriodHodge J d hd)
  letI : IsFinite g := positiveDiagonalNativeTrace_isFinite J d hd g hover hg
  letI : SmoothOfRelativeDimension 1 (structureMorphism V) :=
    projectiveScheme_structure_smoothOfRelativeDimension V
  have hn := positiveDiagonalNativeTrace_genericImage_not_closed J d hd g hover hg
  have hgen : g (_root_.genericPoint (projectiveScheme (model J))) =
      _root_.genericPoint (projectiveScheme V) := by
    by_contra h
    exact hn (isClosed_singleton_of_nongeneric_of_smoothCurve ℂ (structureMorphism V) _ h)
  have hsub : closure ({_root_.genericPoint (projectiveScheme V)} : Set (projectiveScheme V)) ⊆
      Set.range g := closure_minimal (Set.singleton_subset_iff.mpr ⟨_,hgen⟩) g.isClosedMap.isClosed_range
  rw [(genericPoint_spec (projectiveScheme V)).def] at hsub
  exact ⟨fun y => hsub (Set.mem_univ y)⟩

include hover hg hgroup in
theorem positiveDiagonalNativeTrace_flat : Flat g := by
  letI : IsFinite g := positiveDiagonalNativeTrace_isFinite J d hd g hover hg
  letI : Surjective g := positiveDiagonalNativeTrace_surjective J d hd g hover hg
  letI : SmoothOfRelativeDimension 1 (structureMorphism (model (positiveDiagonalPeriodHodge J d hd))) :=
    projectiveScheme_structure_smoothOfRelativeDimension _
  exact flat_of_dominant_integral_to_smoothCurve ℂ
    (structureMorphism (model (positiveDiagonalPeriodHodge J d hd))) g

/-- Full produced finite-flat-surjective native group morphism; no geometric
finiteness, nonclosed-image, or comparison premise appears in this endpoint. -/
theorem exists_positiveDiagonalNativeTraceFiniteFlatGroupHom :
    ∃ g : projectiveScheme (model J) ⟶
        projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)),
    ∃ hover : g ≫ structureMorphism (model (positiveDiagonalPeriodHodge J d hd)) =
        structureMorphism (model J),
      (nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd) ∧
      (yOriginSection (model J) ≫ g = yOriginSection (model (positiveDiagonalPeriodHodge J d hd))) ∧
      IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme (model J)).overObj ⟶
        (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj) ∧
      IsFinite g ∧ Flat g ∧ Surjective g := by
  obtain ⟨g,hover,hgen,hpoint,hgroup,hmul⟩ := exists_positiveDiagonalNativeTraceGroupHom J d hd
  letI := hgroup
  exact ⟨g,hover,hgen,hpoint,hgroup,
    positiveDiagonalNativeTrace_isFinite J d hd g hover hgen,
    positiveDiagonalNativeTrace_flat J d hd g hover hgen,
    positiveDiagonalNativeTrace_surjective J d hd g hover hgen⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_genericImage_not_closed
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_isFinite
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_surjective
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_flat

#print axioms VasiuICM.StandardModularPeriodUniformization.exists_positiveDiagonalNativeTraceFiniteFlatGroupHom
