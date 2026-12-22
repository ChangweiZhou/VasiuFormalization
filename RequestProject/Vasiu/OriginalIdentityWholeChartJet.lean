import RequestProject.Vasiu.WholeChartSelectedStalkJet
import RequestProject.Vasiu.AbelianCurveIntegral
import RequestProject.Vasiu.FieldSectionPointPrime

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The retained parameter map on the original abelian curve. Its pulled-back
coordinate belongs to the actual identity ideal; it is NOT asserted to generate
that ideal on the whole chart, where complementary branches remain present. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

private theorem identity_closedImmersion : IsClosedImmersion A.one := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  exact IsClosedImmersion.of_comp A.one A.hom

theorem identity_section_mem_ideal_of_germ_nonunit
    (s : Spec (.of K)) (U : A.carrier.affineOpens) (hx : A.one s ∈ U.1)
    (b : Γ(A.carrier,U.1))
    (hb : ¬ IsUnit (A.carrier.presheaf.germ U.1 (A.one s) hx b)) :
    b ∈ A.one.ker.ideal U := by
  letI := A.identity_closedImmersion
  let V : (Spec (.of K)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hpre : A.one ⁻¹ᵁ U.1 = V.1 := by
    apply top_unique
    intro y hy
    change A.one y ∈ U.1
    simpa only [Subsingleton.elim y s] using! hx
  rw [IdentityChart.sectionIdeal_eq_primeIdealOf A.one U V hpre s (by trivial)]
  rw [U.2.primeIdealOf_eq_map_closedPoint]
  change A.carrier.presheaf.germ U.1 (A.one s) _ b ∈
    IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s))
  exact (IsLocalRing.mem_maximalIdeal _).mpr hb

theorem identity_wholeChart_selected_stalkJet
    (s : Spec (.of K)) (t : A.carrier.presheaf.stalk (A.one s))
    (htmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t})
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g] (N : ℕ) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    A.carrier.fromSpecStalk (A.one s) ≫ g =
      genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t →
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let B := Γ(A.carrier,W)
    let J : Ideal B := (Ideal.span {(Polynomial.X : Polynomial K) ^ (N+1)}).map
      (chartPolynomialScalar K g 0 1 (by decide))
    ∃ hx : A.one s ∈ W,
      chartPolynomialScalar K g 0 1 (by decide) Polynomial.X ∈ A.one.ker.ideal ⟨W,hW⟩ ∧
      SelectedJetFactor B (A.carrier.presheaf.stalk (A.one s))
        (A.carrier.presheaf.germ W (A.one s) hx).hom
        ((IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s))).comap
          (A.carrier.presheaf.germ W (A.one s) hx).hom) J t N := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  intro halign
  dsimp only
  letI : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  letI := A.identity_closedImmersion
  have hxclosed : IsClosed {A.one s} := by
    simpa only [Set.image_singleton] using! A.one.isClosedEmbedding.isClosedMap {s} isClosed_singleton
  have ht : ¬ IsUnit t := by
    apply (IsLocalRing.mem_maximalIdeal _).mp
    rw [htmax]
    exact Ideal.subset_span (Set.mem_singleton t)
  obtain ⟨hx, hfactor⟩ := wholeChart_exists_selected_stalkJet K A.hom (A.one s)
    hxclosed t ht g N halign
  refine ⟨hx, ?_, hfactor⟩
  apply A.identity_section_mem_ideal_of_germ_nonunit s _ hx
  obtain ⟨hx', hcoord⟩ := RationalExtension.pullback_coordinate_of_stalk_alignment
    K (A.one s) t g halign
  rw [chartPolynomialScalar_X]
  simpa only [hcoord] using! ht

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identity_wholeChart_selected_stalkJet
