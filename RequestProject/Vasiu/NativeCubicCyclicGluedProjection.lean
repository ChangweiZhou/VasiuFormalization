import RequestProject.Vasiu.NativeCubicCyclicLocalGluingCompatibility

/-! Actual original cubic-to-glued-quotient morphism. Its overlap compatibility
is derived from the produced image-overlap isomorphism and its source laws;
no global morphism or gluing compatibility is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicGluedQuotientProjection :
    projectiveScheme W ⟶ nativeCyclicGluedQuotient W n hu P Q hn hb :=
  (nativeCyclicSourceOpenCover W n hu P Q hn hb).glueMorphisms
    (nativeCyclicLocalGluingMap W n hu P Q hn hb)
    (nativeCyclicLocalGluingMap_compatibility W n hu P Q hn hb)

@[reassoc] theorem nativeCyclicGluedQuotientProjection_chart (b : Fin 2) :
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).f b ≫
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb =
        nativeCyclicLocalGluingMap W n hu P Q hn hb b :=
  (nativeCyclicSourceOpenCover W n hu P Q hn hb).ι_glueMorphisms _ _ b

theorem nativeCyclicGluedQuotientProjection_over :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb = structureMorphism W := by
  apply (nativeCyclicSourceOpenCover W n hu P Q hn hb).hom_ext
  intro b
  rw [← Category.assoc, nativeCyclicGluedQuotientProjection_chart]
  exact nativeCyclicLocalGluingMap_over W n hu P Q hn hb b

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicLocalGluingMap_compatibility
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientProjection_over
