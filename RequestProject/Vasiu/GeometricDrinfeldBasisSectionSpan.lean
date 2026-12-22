import RequestProject.Vasiu.FiniteGeometricFieldSchemePoints
import RequestProject.Vasiu.IntrinsicLowerTorsionLabels
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeBasisDisjoint

/-! Original graph-divisor bases span and distinguish actual geometric-field
group sections. Coverage is supplied by the checked intrinsic torsion kernel,
not a point-count or a rank formula. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of K)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable {n : ℕ} [NeZero n] [Etale (G.torsion n).hom]
local notation "S" => Spec (CommRingCat.of K)

 theorem geometricBasis_section_span (hn : 2 ≤ n)
    (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver n (𝟙 S) P Q)
    (T : SchemeHomOver (𝟙 S) G.hom)
    (hT : (schemeHomOverToOverHom T)^n = 1) :
    ∃ i : Fin (n*n), G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q i = T.val := by
  letI : Smooth G.hom := SmoothOfRelativeDimension.smooth (n := 1) G.hom
  let t : S ⟶ (G.torsion n).carrier := pullback.lift T.val (𝟙 S)
    ((G.section_pow_eq_one_iff (𝟙 S) T n).mp hT)
  have ht : t ≫ G.torsionIncl n = T.val := pullback.lift_fst _ _ _
  obtain ⟨i, y, hi⟩ := G.lowerTorsionLabels_cover hn (dvd_refl n) P Q hb
    (hb.generators_pow_eq_one G (𝟙 S) hn).1
    (hb.generators_pow_eq_one G (𝟙 S) hn).2 (t (IsLocalRing.closedPoint K))
  have hy : y = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  subst y
  refine ⟨DrinfeldIndex.lowerPairIndex (n := n) i, ?_⟩
  apply geometricFieldScheme_section_ext G.hom
    _ T.val (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n (𝟙 S) P Q _) T.property
  have hl := congrArg (fun f : S ⟶ G.carrier => f (IsLocalRing.closedPoint K))
    (G.lowerTorsionLabel_incl (dvd_refl n) P Q
      (hb.generators_pow_eq_one G (𝟙 S) hn).1
      (hb.generators_pow_eq_one G (𝟙 S) hn).2 i)
  have hh := congrArg (fun z => G.torsionIncl n z) hi
  have ht' := congrArg (fun f : S ⟶ G.carrier => f (IsLocalRing.closedPoint K)) ht
  exact hl.symm.trans (hh.trans ht')

 theorem geometricBasis_tuple_injective
    (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver n (𝟙 S) P Q) :
    Function.Injective (G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q) := by
  intro i j hij
  by_contra hne
  have he := congrArg (fun f : S ⟶ G.carrier => f (IsLocalRing.closedPoint K)) hij
  exact Set.disjoint_iff_forall_ne.mp (hb.section_ranges_disjoint G hne)
    ⟨IsLocalRing.closedPoint K, rfl⟩ ⟨IsLocalRing.closedPoint K, rfl⟩ he

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_section_span
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_tuple_injective
