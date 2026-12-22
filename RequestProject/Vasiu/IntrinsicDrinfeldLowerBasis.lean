import RequestProject.Vasiu.IntrinsicLowerTorsionLabels
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeBasisDisjoint
import RequestProject.Vasiu.IntrinsicDrinfeldBasisOfLabeledKernelIso

/-! A genuine upper intrinsic basis produces the lower intrinsic basis on the
same group scheme. Open lower labels are disjoint by upper graph disjointness
and cover by the actual annihilated-index theorem. Their coproduct is therefore
the actual lower torsion scheme, and the original graph-divisor basis follows. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
local notation "S" => Spec (CommRingCat.of R)
variable {m n : ℕ} [NeZero m] [NeZero n]

 theorem lowerTorsionLabels_disjoint [Etale (G.torsion n).hom]
    (hmn : m ∣ n) (P Q : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver n (𝟙 S) P Q)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) :
    Pairwise fun i j : Fin (m*m) =>
      Disjoint (Set.range (G.lowerTorsionLabel hmn P Q hP hQ i))
        (Set.range (G.lowerTorsionLabel hmn P Q hP hQ j)) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have hind : DrinfeldIndex.lowerPairIndex (n := n) i ≠ DrinfeldIndex.lowerPairIndex j :=
    fun hh => hij (DrinfeldIndex.lowerPairIndex_injective hmn hh)
  apply Set.disjoint_iff_forall_ne.mp (h.section_ranges_disjoint G hind)
    ⟨x, rfl⟩ ⟨y, rfl⟩
  have hh := congrArg (fun z => G.torsionIncl m z) hxy
  change (G.lowerTorsionLabel hmn P Q hP hQ i ≫ G.torsionIncl m) x =
    (G.lowerTorsionLabel hmn P Q hP hQ j ≫ G.torsionIncl m) y at hh
  rw [G.lowerTorsionLabel_incl, G.lowerTorsionLabel_incl] at hh
  exact hh

 theorem lowerTorsionLabelMap_isIso [Etale (G.torsion n).hom] [Etale (G.torsion m).hom]
    (hn : 2 ≤ n) (hmn : m ∣ n) (P Q : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver n (𝟙 S) P Q)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) :
    IsIso (Sigma.desc (G.lowerTorsionLabel hmn P Q hP hQ)) := by
  letI : ∀ i, IsOpenImmersion (G.lowerTorsionLabel hmn P Q hP hQ i) := fun i =>
    G.torsionLabelLift_isOpenImmersion m _ _ _ _ i
  letI : IsOpenImmersion (Sigma.desc (G.lowerTorsionLabel hmn P Q hP hQ)) :=
    isOpenImmersion_sigmaDesc _ _ (G.lowerTorsionLabels_disjoint hmn P Q h hP hQ)
  letI : Surjective (Sigma.desc (G.lowerTorsionLabel hmn P Q hP hQ)) := by
    constructor
    intro z
    obtain ⟨i, y, hy⟩ := G.lowerTorsionLabels_cover hn hmn P Q h hP hQ z
    refine ⟨Sigma.ι (fun _ : Fin (m*m) => S) i y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    exact hy
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩

 theorem IsDrinfeldBasisOver.lower [Etale (G.torsion n).hom] [Etale (G.torsion m).hom]
    (hn : 2 ≤ n) (hmn : m ∣ n) {P Q : SchemeHomOver (𝟙 S) G.hom}
    (h : G.IsDrinfeldBasisOver n (𝟙 S) P Q) :
    G.IsDrinfeldBasisOver m (𝟙 S)
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (n/m) P)
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (n/m) Q) := by
  obtain ⟨hP,hQ⟩ := h.generators_pow_eq_one G (𝟙 S) hn
  let l := G.lowerTorsionLabel hmn P Q hP hQ
  letI : IsIso (Sigma.desc l) := G.lowerTorsionLabelMap_isIso hn hmn P Q h hP hQ
  apply G.isDrinfeldBasisOver_of_labeledKernelIso _ _ (asIso (Sigma.desc l))
  intro i
  simp only [asIso_hom, Sigma.ι_desc_assoc]
  exact G.torsionLabelLift_incl m _ _ _ _ i

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.lowerTorsionLabelMap_isIso
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.lower
