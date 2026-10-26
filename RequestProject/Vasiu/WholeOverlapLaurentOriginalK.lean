import RequestProject.Vasiu.WholeOverlapRestrictionCoordinates
import RequestProject.Vasiu.OriginalChartScalarTower

/-! The common Laurent action on the whole overlap respects the ORIGINAL
structural K-action on source functions. This is derived from the actual
zero-chart constant square and restriction naturality, not transported by
choosing a basis. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

theorem wholeOverlapLaurentMap_original_tower (K : Type u) [Field K]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (hbase : g ≫ p1Struct K = sX) :
    letI := sX.sectionsAlgebra (g ⁻¹ᵁ (U₀ K ⊓ U₁ K))
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    IsScalarTower K (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K)) := by
  letI := sX.sectionsAlgebra (g ⁻¹ᵁ (U₀ K ⊓ U₁ K))
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro k
  change structuralSectionMap K sX (g ⁻¹ᵁ (U₀ K ⊓ U₁ K)) k =
    wholeOverlapLaurentMap K g (LaurentPolynomial.C k)
  have hz := wholeOverlapLaurentMap_zero K g (Polynomial.C k)
  rw [Polynomial.toLaurent_C, chartPolynomialScalar_C K sX g hbase] at hz
  have hn := congrArg (fun f => f.hom k)
    (sX.constToPresheaf.naturality (homOfLE
      (g.preimage_mono (show U₀ K ⊓ U₁ K ≤ U₀ K from inf_le_left))).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hn
  change structuralSectionMap K sX (g ⁻¹ᵁ (U₀ K ⊓ U₁ K)) k =
    resO (g.preimage_mono inf_le_left) (structuralSectionMap K sX (g ⁻¹ᵁ U₀ K) k) at hn
  exact hn.trans hz

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.wholeOverlapLaurentMap_original_tower
