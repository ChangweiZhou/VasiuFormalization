import RequestProject.Vasiu.OriginalAffineRestrictionExistsOpenStage
import RequestProject.Vasiu.CoefficientStageRightFlattenOpenImmersion
import RequestProject.Vasiu.CoefficientStageExtensionBijective
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! All SAME chosen original restriction maps are open immersions at ONE
finite coefficient stage. Both nested stages and later enlargements are
identified by the constructed Cartesian/flattening squares, never by a fresh
choice of maps. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

theorem finiteAffineRestriction_exists_flat_open_stage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U) :
    ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom ((F.extend hDE).map a).toRingHom)) := by
  obtain ⟨E,hDE,hE,T,hT,hopen⟩ := A.finiteAffineRestriction_exists_open_stage M D hD F a
  let K := flattenCoefficientStage E T
  let hEK : E ≤ K := le_flattenCoefficientStage E T
  letI : IsOpenImmersion (Spec.map (tensorCoefficientRingMap E T ((F.extend hDE).map a))) := hopen
  have hh := coefficientStageRightFlatten_isOpenImmersion E T ((F.extend hDE).map a)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (coefficientStageScalarMapExtension hEK
      (coefficientStageScalarMapExtension hDE (F.map a))).toRingHom)) at hh
  rw [coefficientStageScalarMapExtension_trans] at hh
  exact ⟨K,hDE.trans hEK,flattenCoefficientStage_fg E hE T hT,hh⟩

theorem finiteAffineRestrictions_exists_common_open_stage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D) :
    ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
      ∀ a : A.AffineFamilyRestrictionIndex U,
        IsOpenImmersion (Spec.map (CommRingCat.ofHom ((F.extend hDE).map a).toRingHom)) := by
  classical
  letI : Fintype (A.AffineFamilyRestrictionIndex U) := Fintype.ofFinite _
  have hind (a : A.AffineFamilyRestrictionIndex U) :=
    A.finiteAffineRestriction_exists_flat_open_stage M D hD F a
  choose K hDK hK hopen using hind
  obtain ⟨E,hDE,hE,hKE⟩ := finite_coefficient_stages_common_upper_bound D hD K hK
  refine ⟨E,hDE,hE,?_⟩
  intro a
  letI := hopen a
  have hh := coefficientStageScalarMapExtension_isOpenImmersion (hKE a)
    ((F.extend (hDK a)).map a)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (coefficientStageScalarMapExtension (hKE a)
      (coefficientStageScalarMapExtension (hDK a) (F.map a))).toRingHom)) at hh
  rw [coefficientStageScalarMapExtension_trans] at hh
  exact hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestriction_exists_flat_open_stage
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestrictions_exists_common_open_stage
