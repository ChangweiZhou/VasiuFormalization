import RequestProject.Vasiu.DeuringThreeFiniteGlobalExtension
import RequestProject.Vasiu.DeuringThreeGlobalGroupHom

/-! A finite surjective morphism respecting the independent native groups.
Surjectivity comes from the actual nonclosed generic image, not an isogeny
or quotient assumption. No degree or flatness assertion is made here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : IsIntegral (projectiveScheme (targetCurve a b)) :=
  projectiveScheme_isIntegral (targetCurve a b)

theorem globalExtension_surjective
    (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
    (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
    (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
        (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
      nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b)) : Surjective g := by
  letI := target_isElliptic a b
  letI : IsFinite g := globalExtension_isFinite a b g hover hgeneric
  letI : SmoothOfRelativeDimension 1 (structureMorphism (targetCurve a b)) :=
    projectiveScheme_structure_smoothOfRelativeDimension (targetCurve a b)
  have hn : ¬ IsClosed ({g (_root_.genericPoint (projectiveScheme (sourceCurve a b)))} :
      Set (projectiveScheme (targetCurve a b))) := by
    let z := IsLocalRing.closedPoint ((projectiveScheme (sourceCurve a b)).presheaf.stalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))))
    have he := congrArg (fun f => f z) hgeneric
    simp only [z, Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at he
    rw [he]
    exact nativeGenericImage_not_isClosed a b z
  have hg : g (_root_.genericPoint (projectiveScheme (sourceCurve a b))) =
      _root_.genericPoint (projectiveScheme (targetCurve a b)) := by
    by_contra h
    exact hn (isClosed_singleton_of_nongeneric_of_smoothCurve K
      (structureMorphism (targetCurve a b)) _ h)
  have hsub : closure ({_root_.genericPoint (projectiveScheme (targetCurve a b))} :
      Set (projectiveScheme (targetCurve a b))) ⊆ Set.range g :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨_, hg⟩) g.isClosedMap.isClosed_range
  rw [(genericPoint_spec (projectiveScheme (targetCurve a b))).def] at hsub
  exact ⟨fun y => hsub (Set.mem_univ y)⟩

theorem exists_finiteSurjectiveGlobalGroupHom :
    letI := target_isElliptic a b
    ∃ g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b),
    ∃ hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b),
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
          (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
        nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
          (canonicalLocalizedAffineMap a b) ∧
      yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b) ∧
      IsMonHom (Over.homMk g hover :
        (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
          (projectiveCommGroupScheme (targetCurve a b)).overObj) ∧
      (∀ n : ℕ, (projectiveCommGroupScheme (sourceCurve a b)).mulByN n ≫ g =
        g ≫ (projectiveCommGroupScheme (targetCurve a b)).mulByN n) ∧
      IsFinite g ∧ Surjective g := by
  letI := target_isElliptic a b
  obtain ⟨g, hover, hgeneric, hpoint, hgroup, hn⟩ := exists_globalGroupHom a b
  exact ⟨g, hover, hgeneric, hpoint, hgroup, hn,
    globalExtension_isFinite a b g hover hgeneric,
    globalExtension_surjective a b g hover hgeneric⟩

#print axioms globalExtension_surjective
#print axioms exists_finiteSurjectiveGlobalGroupHom
end VasiuICM.DeuringThreeCandidate
