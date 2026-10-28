import RequestProject.Vasiu.ProjectiveIdealChartRestriction
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
variable {A : Type u} [CommRing A] {σ : Type*}
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The literal chart quotient maps to sections on the actual closed
subscheme, not to a separately chosen quotient model. -/
def projectiveIdealChartSectionMap (I : (Proj 𝒜).IdealSheafData)
    (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Away 𝒜 f →+* Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen 𝒜 f) :=
  (I.subschemeι.app (Proj.basicOpen 𝒜 f)).hom.comp (Proj.awayToSection 𝒜 f).hom

theorem projectiveIdealChartSectionMap_ker (I : (Proj 𝒜).IdealSheafData)
    (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    RingHom.ker (projectiveIdealChartSectionMap 𝒜 I f hf hd) =
      projectiveIdealChart 𝒜 I f hf hd := by
  rw [projectiveIdealChartSectionMap,← RingHom.comap_ker,
    I.ker_subschemeι_app ⟨Proj.basicOpen 𝒜 f,Proj.isAffineOpen_basicOpen 𝒜 f hf hd⟩]
  rfl

theorem projectiveIdealChartSectionMap_surjective (I : (Proj 𝒜).IdealSheafData)
    (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Function.Surjective (projectiveIdealChartSectionMap 𝒜 I f hf hd) :=
  (I.subschemeι_app_surjective
    ⟨Proj.basicOpen 𝒜 f,Proj.isAffineOpen_basicOpen 𝒜 f hf hd⟩).comp
    (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway 𝒜 f hf hd).hom).2

theorem exists_projectiveIdealChart_quotient_sections_equiv
    (I : (Proj 𝒜).IdealSheafData) (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    ∃ E : (Away 𝒜 f ⧸ projectiveIdealChart 𝒜 I f hf hd) ≃+*
        Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen 𝒜 f),
      ∀ z, E (Ideal.Quotient.mk _ z) = projectiveIdealChartSectionMap 𝒜 I f hf hd z := by
  let φ := projectiveIdealChartSectionMap 𝒜 I f hf hd
  have hsurj : Function.Surjective φ := projectiveIdealChartSectionMap_surjective 𝒜 I f hf hd
  have hker : RingHom.ker φ = projectiveIdealChart 𝒜 I f hf hd :=
    projectiveIdealChartSectionMap_ker 𝒜 I f hf hd
  rw [← hker]
  exact ⟨φ.quotientKerEquivOfSurjective hsurj,
    fun z => RingHom.quotientKerEquivOfSurjective_apply_mk hsurj z⟩

end VasiuICM
#print axioms VasiuICM.projectiveIdealChartSectionMap_ker
#print axioms VasiuICM.projectiveIdealChartSectionMap_surjective
#print axioms VasiuICM.exists_projectiveIdealChart_quotient_sections_equiv
