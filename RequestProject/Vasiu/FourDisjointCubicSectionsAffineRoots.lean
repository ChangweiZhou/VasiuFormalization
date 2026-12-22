import RequestProject.Vasiu.WeierstrassCubicFieldPointClassification
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeAffineMarking

/-! Four actual nonzero three-torsion sections, separated also from each
other's inverses, produce four distinct original division-polynomial roots.
The affine charts are derived, not supplied. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

 theorem exists_four_affine_roots_of_disjoint_sections
    (s : Fin 4 → SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom)
    (hcube : ∀ i, (schemeHomOverToOverHom (s i))^3=1)
    (hzero : ∀ i, Disjoint (Set.range (s i).val) (Set.range (yOriginSection W)))
    (hself : ∀ i, Disjoint (Set.range (s i).val)
      (Set.range ((s i).val ≫ projectiveNegation W)))
    (hpair : Pairwise fun i j => Disjoint (Set.range (s i).val) (Set.range (s j).val))
    (hneg : ∀ i j, Disjoint (Set.range (s i).val)
      (Set.range ((s j).val ≫ projectiveNegation W))) :
    ∃ f : Fin 4 → (AffineCoordinateRing W →ₐ[K] K),
      (∀ i, affineAlgSection W (f i) = (s i).val) ∧
      (∀ i, W.Ψ₃.eval (f i (affineX W)) = 0) ∧
      Function.Injective (fun i => f i (affineX W)) := by
  classical
  have ha (i : Fin 4) : ∃ f : AffineCoordinateRing W →ₐ[K] K,
      affineAlgSection W f = (s i).val := by
    rcases fieldSection_eq_origin_or_affine W (s i) with hz | hf
    · exfalso
      exact Set.disjoint_iff_forall_ne.mp (hzero i)
        ⟨(⊥ : PrimeSpectrum K), rfl⟩ ⟨(⊥ : PrimeSpectrum K), rfl⟩
        (congrArg (fun f : Spec (CommRingCat.of K) ⟶ projectiveScheme W =>
          f (⊥ : PrimeSpectrum K)) hz)
    · exact hf
  choose f hf using ha
  refine ⟨f, hf, ?_, ?_⟩
  · intro i
    have hd := isUnit_tangent_denominator_of_disjoint_inverse W (f i)
      (by simpa only [hf i] using! hself i)
    have hs : affineGroupSection W (f i) = s i := Subtype.ext (hf i)
    have hc := hcube i
    rw [← hs] at hc
    have he := section_double_eq_inverse_of_cube_eq_one W (affineGroupSection W (f i)) hc
    have hr := prePsi_three_eq_zero_of_double_eq_inverse W (f i) hd he
    simpa only [WeierstrassCurve.preΨ_three] using! hr
  · intro i j hij
    by_contra hne
    have hu := isUnit_X_sub_of_disjoint_and_disjoint_inverse W (f i) (f j)
      (by simpa only [hf i, hf j] using! hpair hne)
      (by simpa only [hf i, hf j] using! hneg i j)
    exact hu.ne_zero (sub_eq_zero.mpr hij.symm)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.exists_four_affine_roots_of_disjoint_sections
