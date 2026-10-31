import Mathlib.Analysis.Complex.Polynomial.Basic
import RequestProject.Vasiu.NativeCubicTraceOpenScalars
import RequestProject.Vasiu.FiniteTypeDomainComplexEvaluationDetection
import RequestProject.Vasiu.WeierstrassCubicFieldPointClassification

/-! A genuine complex point in the intersection of an original nonempty
regular open and its translate. This enables global point readback by group
cancellation, with no analytic continuity or finite-exception assumption. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open RationalExtension
variable (W : WeierstrassCurve ℂ) [W.IsElliptic]
local instance nativeCubicRegularShiftIntegral : IsIntegral (projectiveScheme W) :=
  projectiveScheme_isIntegral W

 theorem exists_algHom_complex_of_finiteType_domain
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    Nonempty (A →ₐ[ℂ] ℂ) := by
  classical
  by_contra hn
  apply one_ne_zero (α := A)
  exact finiteTypeDomain_eq_zero_of_all_algHom ℂ A 1 (fun f => False.elim (hn ⟨f⟩))

/-- Both Q and Q+P lie in the supplied ORIGINAL regular open. -/
 theorem exists_point_and_translate_in_regular_open
    {A : Type} [CommRing A]
    (j : Spec (CommRingCat.of A) ⟶ projectiveScheme W) [IsOpenImmersion j]
    [Nonempty (Spec (CommRingCat.of A))] (P : W.toAffine.Point) :
    ∃ Q : W.toAffine.Point,
      Set.range (affinePointToSection W Q).val ⊆ Set.range j ∧
      Set.range (affinePointToSection W (Q+P)).val ⊆ Set.range j := by
  classical
  let e := affinePointTranslationIso W P
  let U : (projectiveScheme W).Opens := j.opensRange ⊓ e.hom ⁻¹ᵁ j.opensRange
  have hg : _root_.genericPoint (projectiveScheme W) ∈ U := by
    constructor
    · exact Scheme.Hom.mem_opensRange.mpr (genericPoint_mem_openImmersion_range j)
    · change e.hom (_root_.genericPoint (projectiveScheme W)) ∈ j.opensRange
      rw [dominant_genericPoint]
      exact Scheme.Hom.mem_opensRange.mpr (genericPoint_mem_openImmersion_range j)
  obtain ⟨B,k,hk,hgk,hU⟩ := Scheme.exists_affine_mem_range_and_range_subset hg
  letI : IsOpenImmersion k := hk
  letI : Nonempty (Spec B) := ⟨hgk.choose⟩
  letI : IsDomain B := traceOpen_isDomain W k hgk
  letI : Algebra ℂ B := (traceOpenBaseMap W k).toAlgebra
  letI : Algebra.FiniteType ℂ B := traceOpenBaseMap_finiteType W k
  let f : B →ₐ[ℂ] ℂ := Classical.choice (exists_algHom_complex_of_finiteType_domain B)
  let s := traceOpenAlgPointSection W k f
  obtain ⟨Q,hQ⟩ := affinePointToSection_surjective W s
  have hs : (affinePointToSection W Q).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ k :=
    congrArg Subtype.val hQ
  refine ⟨Q,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    rw [hs]
    exact Scheme.Hom.mem_opensRange.mp ((hU ⟨_,rfl⟩).1)
  · rw [← affinePointTranslationIso_on_point W P Q,hs]
    rintro _ ⟨p,rfl⟩
    exact Scheme.Hom.mem_opensRange.mp ((hU ⟨_,rfl⟩).2)

/-- Agreement of genuine group homomorphisms on one original nonempty open
forces agreement at every original point, by an actually produced shift. -/
 theorem pointAddHom_eq_of_regular_open
    {A : Type} [CommRing A]
    (j : Spec (CommRingCat.of A) ⟶ projectiveScheme W) [IsOpenImmersion j]
    [Nonempty (Spec (CommRingCat.of A))]
    {B : Type*} [AddGroup B] (f g : W.toAffine.Point →+ B)
    (hfg : ∀ Q : W.toAffine.Point,
      Set.range (affinePointToSection W Q).val ⊆ Set.range j → f Q = g Q) : f = g := by
  classical
  ext P
  obtain ⟨Q,hQ,hQP⟩ := exists_point_and_translate_in_regular_open W j P
  apply add_left_cancel (a := f Q)
  rw [← f.map_add, hfg (Q+P) hQP, g.map_add, hfg Q hQ]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.exists_point_and_translate_in_regular_open

#print axioms VasiuICM.WeierstrassCubic.pointAddHom_eq_of_regular_open
