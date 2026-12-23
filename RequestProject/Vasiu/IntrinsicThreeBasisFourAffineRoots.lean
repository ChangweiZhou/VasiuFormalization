import RequestProject.Vasiu.IntrinsicThreeFourSectionLabels
import RequestProject.Vasiu.FourDisjointCubicSectionsAffineRoots

/-! Four distinct roots are produced from the literal full intrinsic basis;
no polynomial splitting, affine coordinates or distinct-root premise is supplied. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open CommGroupSchemeOver
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem intrinsicThreeBasis_exists_four_affine_roots
    (h3 : IsUnit (3 : K))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (h : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ f : Fin 4 → (AffineCoordinateRing W →ₐ[K] K),
      (∀ i, affineAlgSection W (f i) =
        ((projectiveCommGroupScheme W).threeFourSection P Q i).val) ∧
      (∀ i, W.Ψ₃.eval (f i (affineX W)) = 0) ∧
      Function.Injective (fun i => f i (affineX W)) := by
  let G := projectiveCommGroupScheme W
  letI : IsSeparated G.hom := by
    change IsSeparated (structureMorphism W)
    dsimp only [structureMorphism]
    infer_instance
  letI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Etale (G.torsion 3).hom := projectiveCommGroupScheme_torsion_etale W 3 h3
  obtain ⟨hP,hQ⟩ := h.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  have hd := h.section_ranges_disjoint G
  have hz : G.toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 _) P Q (0 : Fin 9) =
      yOriginSection W := by
    change (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q 0 0).val = _
    simpa only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_zero,
      RelativeGroupLaw.one_mul] using! (show G.one = yOriginSection W from rfl)
  have hi0 : ∀ k : Fin 4, threeFourIndex k false ≠ (0 : Fin 9) := by decide
  have hi : Function.Injective (fun k : Fin 4 => threeFourIndex k false) := by decide
  have hin : ∀ k l : Fin 4, threeFourIndex k false ≠ threeFourIndex l true := by decide
  have hneg (k l : Fin 4) :
      Disjoint (Set.range (G.threeFourSection P Q k).val)
        (Set.range ((G.threeFourSection P Q l).val ≫ projectiveNegation W)) := by
    have hh := hd (hin k l)
    dsimp only at hh
    rw [← G.threeFourSection_label P Q k,
      G.threeFourSection_inverse_label P Q hP hQ l] at hh
    exact hh
  apply exists_four_affine_roots_of_disjoint_sections W (G.threeFourSection P Q)
  · exact G.threeFourSection_cube P Q hP hQ
  · intro k
    have hh := hd (hi0 k)
    dsimp only at hh
    rw [← G.threeFourSection_label P Q k, hz] at hh
    exact hh
  · intro k
    exact hneg k k
  · intro k l hkl
    have hh := hd (fun he => hkl (hi he))
    dsimp only at hh
    rw [← G.threeFourSection_label P Q k, ← G.threeFourSection_label P Q l] at hh
    exact hh
  · exact hneg

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_exists_four_affine_roots
