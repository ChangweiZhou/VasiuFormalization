import RequestProject.Vasiu.NativeCyclicGeneratorComparisonFactor
import RequestProject.Vasiu.EpiMutualFactorizationIso

/-! Mutual generation, not literal equality of ordered defining bases,
canonically identifies the two actual cyclic quotient schemes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q P' Q' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P' Q')
variable (a b : ℕ)
variable (hP : schemeHomOverToOverHom P = (schemeHomOverToOverHom P')^a)
variable (hP' : schemeHomOverToOverHom P' = (schemeHomOverToOverHom P)^b)

def nativeCyclicMutualGeneratorComparisonIso :
    nativeCyclicGluedQuotient W n hu P Q hn hb ≅
      nativeCyclicGluedQuotient W n hu P' Q' hn hb' := by
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  have hq' := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P' Q' hn hb'
  letI : Etale (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.1
  letI : Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.2
  letI : Etale (nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb') := hq'.2.1
  letI : Surjective (nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb') := hq'.2.2
  letI := Flat.epi_of_flat_of_surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
  letI := Flat.epi_of_flat_of_surjective (nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb')
  exact epiMutualFactorizationIso
    (nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb')
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGeneratorComparisonMap W n hu P' Q' P Q hn hb' hb b hP')
    (nativeCyclicGeneratorComparisonMap W n hu P Q P' Q' hn hb hb' a hP)
    (nativeCyclicGeneratorComparisonMap_projection W n hu P' Q' P Q hn hb' hb b hP')
    (nativeCyclicGeneratorComparisonMap_projection W n hu P Q P' Q' hn hb hb' a hP)

@[reassoc] theorem nativeCyclicMutualGeneratorComparisonIso_projection :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      (nativeCyclicMutualGeneratorComparisonIso W n hu P Q P' Q' hn hb hb' a b hP hP').hom =
      nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb' :=
  nativeCyclicGeneratorComparisonMap_projection W n hu P Q P' Q' hn hb hb' a hP

@[reassoc] theorem nativeCyclicMutualGeneratorComparisonIso_image
    {X : Scheme} (s : X ⟶ projectiveScheme W) :
    (s ≫ nativeCyclicGluedQuotientProjection W n hu P Q hn hb) ≫
      (nativeCyclicMutualGeneratorComparisonIso W n hu P Q P' Q' hn hb hb' a b hP hP').hom =
      s ≫ nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb' := by
  rw [Category.assoc,nativeCyclicMutualGeneratorComparisonIso_projection]

theorem nativeCyclicMutualGeneratorComparisonIso_hom_unique
    (f : nativeCyclicGluedQuotient W n hu P Q hn hb ⟶
      nativeCyclicGluedQuotient W n hu P' Q' hn hb')
    (hf : nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫ f =
      nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb') :
    f = (nativeCyclicMutualGeneratorComparisonIso W n hu P Q P' Q' hn hb hb' a b hP hP').hom := by
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  letI : Etale (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.1
  letI : Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.2
  letI := Flat.epi_of_flat_of_surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
  apply (cancel_epi (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)).1
  exact hf.trans (nativeCyclicMutualGeneratorComparisonIso_projection W n hu P Q P' Q' hn hb hb' a b hP hP').symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicMutualGeneratorComparisonIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicMutualGeneratorComparisonIso_image

#print axioms VasiuICM.WeierstrassCubic.nativeCyclicMutualGeneratorComparisonIso_hom_unique
