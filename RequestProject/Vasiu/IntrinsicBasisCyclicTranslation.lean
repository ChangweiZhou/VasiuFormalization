import RequestProject.Vasiu.NativeGroupSectionTranslation
import RequestProject.Vasiu.IntrinsicBasisCyclicOrbitComplements

/-! Native translation permutes the literal cyclic-coset labels. -/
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
variable (n : ℕ) [NeZero n]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1)

def cyclicBasisTranslation (c : ZMod n) : G.carrier ≅ G.carrier :=
  G.sectionTranslationIso (overHomToSchemeHomOver
    (G.drinfeldIndexHom (𝟙 _) P Q hP hQ (Multiplicative.ofAdd (c,0))))

@[reassoc] theorem cyclicBasisTranslation_over (c : ZMod n) :
    (G.cyclicBasisTranslation n P Q hP hQ c).hom ≫ G.hom = G.hom :=
  G.sectionTranslationIso_over _

@[reassoc] theorem cyclicBasisTranslation_on_label (a b c : ZMod n) :
    G.cyclicCosetSection n P Q b a ≫
      (G.cyclicBasisTranslation n P Q hP hQ c).hom =
        G.cyclicCosetSection n P Q b (a+c) := by
  let F := G.drinfeldIndexHom (𝟙 _) P Q hP hQ
  have ht := G.sectionTranslationIso_on_section
    (overHomToSchemeHomOver (F (Multiplicative.ofAdd (c,0))))
    (overHomToSchemeHomOver (F (Multiplicative.ofAdd (a,b))))
  simp only [schemeHomOverToOverHom_overHomToSchemeHomOver] at ht
  have hm : F (Multiplicative.ofAdd (a,b)) * F (Multiplicative.ofAdd (c,0)) =
      F (Multiplicative.ofAdd (a+c,b)) := by
    rw [← map_mul]
    congr 1
    change (a,b) + (c,0) = (a+c,b)
    exact Prod.ext rfl (add_zero b)
  rw [hm] at ht
  simpa only [overHomToSchemeHomOver_coe, F, G.drinfeldIndexHom_left] using! ht

#print axioms cyclicBasisTranslation_on_label
end VasiuICM.CommGroupSchemeOver
