import RequestProject.Vasiu.NativeCubicCyclicQuotientNoetherianSmooth
import RequestProject.Vasiu.NativeCubicCyclicQuotientAbelianSchemeOfSmooth

/-! The SAME produced cyclic quotient is an actual relative-dimension-one
abelian scheme over a Noetherian coefficient ring. Smoothness is now produced,
not supplied. This does not assert Noetherianity of an inverse-limit ring. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicGluedQuotientStructure_relativeDimension_noetherian :
    SmoothOfRelativeDimension 1
      (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  letI := nativeCyclicGluedQuotientStructure_smooth_noetherian W n hu P Q hn hb
  exact nativeCyclicGluedQuotientStructure_relativeDimension_of_smooth W n hu P Q hn hb

def nativeCyclicQuotientAbelianSchemeNoetherian : AbelianSchemeCore (Spec (.of R)) := by
  letI := nativeCyclicGluedQuotientStructure_smooth_noetherian W n hu P Q hn hb
  exact nativeCyclicQuotientAbelianSchemeOfSmooth W n hu P Q hn hb

@[simp] theorem nativeCyclicQuotientAbelianSchemeNoetherian_group :
    (nativeCyclicQuotientAbelianSchemeNoetherian W n hu P Q hn hb).toCommGroupSchemeOver =
      nativeCyclicQuotientCommGroup W n hu P Q hn hb := rfl

@[simp] theorem nativeCyclicQuotientAbelianSchemeNoetherian_hom :
    (nativeCyclicQuotientAbelianSchemeNoetherian W n hu P Q hn hb).hom =
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb := rfl

@[simp] theorem nativeCyclicQuotientAbelianSchemeNoetherian_carrier :
    (nativeCyclicQuotientAbelianSchemeNoetherian W n hu P Q hn hb).carrier =
      nativeCyclicGluedQuotient W n hu P Q hn hb := rfl

theorem nativeCyclicQuotientAbelianSchemeNoetherian_relativeDimension :
    SmoothOfRelativeDimension 1
      (nativeCyclicQuotientAbelianSchemeNoetherian W n hu P Q hn hb).hom :=
  nativeCyclicGluedQuotientStructure_relativeDimension_noetherian W n hu P Q hn hb

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientAbelianSchemeNoetherian
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientAbelianSchemeNoetherian_relativeDimension
