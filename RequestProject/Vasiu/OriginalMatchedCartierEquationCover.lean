import RequestProject.Vasiu.ArbitraryBaseSaturatedCartierChart
import RequestProject.Vasiu.RefinedIdentityCartierEquation
import RequestProject.Vasiu.OriginalBaseChangeIdentitySquare
import RequestProject.Vasiu.ClosedImmersionIdealOffImage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Every point of the actual base change has original/target affine Cartier
charts with the literal pulled-back parameter. Arbitrary S and T: no global
affineness, flat base-change, ideal comparison, or covering premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

theorem exists_matched_identity_cartierEquation_at
    (y : ↥(pullback A.hom g)) :
    ∃ (U : A.carrier.affineOpens) (O : (pullback A.hom g).affineOpens)
      (hO : O.1 ≤ (pullback.fst A.hom g) ⁻¹ᵁ U.1)
      (t : Γ(A.carrier,U.1)),
      y ∈ O.1 ∧ t ∈ nonZeroDivisors Γ(A.carrier,U.1) ∧
      A.one.ker.ideal U = Ideal.span {t} ∧
      ((pullback.fst A.hom g).appLE U.1 O.1 hO).hom t ∈
        nonZeroDivisors Γ(pullback A.hom g,O.1) ∧
      (A.baseChange g).one.ker.ideal O =
        Ideal.span {((pullback.fst A.hom g).appLE U.1 O.1 hO).hom t} := by
  classical
  let f := pullback.fst A.hom g
  let q := pullback.snd A.hom g
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]; infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  letI : IsClosedImmersion ((A.baseChange g).one ≫ q) := by
    change IsClosedImmersion ((A.baseChange g).one ≫ pullback.snd A.hom g)
    rw [A.baseChange_one_comp_snd]; infer_instance
  letI : IsClosedImmersion (A.baseChange g).one :=
    IsClosedImmersion.of_comp (A.baseChange g).one q
  by_cases hx : f.base y ∈ Set.range A.one.base
  · obtain ⟨s,hs⟩ := hx
    obtain ⟨V,U,hsV,hUV,hpre,t,ht,hI⟩ :=
      section_saturated_affine_local_equation_arbitraryBase A.hom A.one
        A.toCommGroupSchemeOver.one_hom s
    have hqp : g.base (q.base y) = s := by
      have hc := congrArg (fun a : pullback A.hom g ⟶ S => a.base y)
        (pullback.condition (f := A.hom) (g := g))
      have he := congrArg (fun a : S ⟶ S => a.base s)
        A.toCommGroupSchemeOver.one_hom
      change A.hom.base (f.base y) = g.base (q.base y) at hc
      change A.hom.base (A.one.base s) = s at he
      exact hc.symm.trans ((congrArg A.hom.base hs.symm).trans he)
    have hyV : q.base y ∈ g ⁻¹ᵁ V.1 := by
      change g.base (q.base y) ∈ V.1
      rwa [hqp]
    obtain ⟨W₀,hW₀,hyW,hWV⟩ := exists_isAffineOpen_mem_and_subset hyV
    let W : T.affineOpens := ⟨W₀,hW₀⟩
    obtain ⟨O,hO,hOeq,ht',hJ⟩ := IdentityChart.exists_refined_identity_cartierEquation
      A.hom A.one A.toCommGroupSchemeOver.one_hom g U V W hUV hWV hpre t ht hI
    have hxU : f.base y ∈ U.1 := by
      rw [← hs]
      change s ∈ A.one ⁻¹ᵁ U.1
      rwa [hpre]
    refine ⟨U,O,hO,t,?_,ht,hI,ht',?_⟩
    · rw [hOeq]
      exact ⟨hxU,hyW⟩
    · simpa only [A.originalSectionBaseChange_eq_baseChange_one g] using! hJ
  · obtain ⟨U,hxU,hdisj,hI⟩ := exists_affine_ker_eq_top_off_image A.one (f.base y) hx
    have hyoff : y ∉ Set.range (A.baseChange g).one.base := by
      rintro ⟨z,hz⟩
      apply hx
      refine ⟨g.base z, ?_⟩
      have h := congrArg (fun a : T ⟶ A.carrier => a.base z)
        (A.baseChange_one_comp_fst g)
      change f.base ((A.baseChange g).one.base z) = A.one.base (g.base z) at h
      exact h.symm.trans (congrArg f.base hz)
    obtain ⟨O₀,hyO₀,hdisjO,hJ₀⟩ :=
      exists_affine_ker_eq_top_off_image (A.baseChange g).one y hyoff
    obtain ⟨a,ha,hya⟩ := O₀.2.exists_basicOpen_le
      ⟨y, show y ∈ f ⁻¹ᵁ U.1 from hxU⟩ hyO₀
    let O := (pullback A.hom g).affineBasicOpen (U := O₀) a
    have hJ : (A.baseChange g).one.ker.ideal O = ⊤ := by
      change (A.baseChange g).one.ker.ideal
        ((A.baseChange g).carrier.affineBasicOpen (U := O₀) a) = ⊤
      rw [← (A.baseChange g).one.ker.map_ideal_basicOpen O₀ a, hJ₀, Ideal.map_top]
    refine ⟨U,O,ha,1,hya,?_,?_,?_,?_⟩
    · exact (nonZeroDivisors Γ(A.carrier,U.1)).one_mem
    · simpa only [Ideal.span_singleton_one] using! hI
    · simp only [map_one]
      exact (nonZeroDivisors Γ(pullback A.hom g,O.1)).one_mem
    · simpa only [map_one, Ideal.span_singleton_one] using! hJ
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_matched_identity_cartierEquation_at
