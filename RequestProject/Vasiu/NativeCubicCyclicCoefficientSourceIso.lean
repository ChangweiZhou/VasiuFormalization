import RequestProject.Vasiu.QuotientCoefficientPullbackSourceIso
import RequestProject.Vasiu.NativeCubicCyclicAmbientCoefficient
import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionInvariance

/-! Source comparison for base change of the SAME actual global quotient.
The isomorphism is constructed from the proved native coefficient square,
and its inverse-labelled equivariance from literal coefficient translations. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicCoefficientSourceIso : projectiveScheme (W.map f) ≅
    pullback (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      (pullback.fst (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
        (Spec.map (CommRingCat.ofHom f))) :=
  quotientCoefficientSourceIso
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
    (structureMorphism W) (nativeCyclicGluedQuotientProjection_over W n hu P Q hn hb)
    (Spec.map (CommRingCat.ofHom f)) (projectiveCoefficientMap W f)
    (structureMorphism (W.map f)) (projectiveCoefficient_isPullback W f)

@[reassoc] theorem nativeCyclicCoefficientSourceIso_fst :
    (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb).hom ≫ pullback.fst _ _ =
      projectiveCoefficientMap W f :=
  quotientCoefficientSourceIso_fst _ _ _ _ _ _ _ _

@[reassoc] theorem nativeCyclicCoefficientSourceIso_snd_snd :
    (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb).hom ≫
      pullback.snd _ _ ≫ pullback.snd _ _ = structureMorphism (W.map f) :=
  quotientCoefficientSourceIso_snd_snd _ _ _ _ _ _ _ _

theorem nativeCyclicCoefficientSourceIso_equivariant (i : Multiplicative (ZMod n)) :
    nativeCyclicAmbientTranslation (W.map f) n
      (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) hn
      (cyclicCoefficientSection_basis W f P Q n hb) i⁻¹ ≫
      (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb).hom =
    (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb).hom ≫
      kernelGraphBaseChangeAction (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
        (pullback.fst (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
          (Spec.map (CommRingCat.ofHom f)))
        (fun c => nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹)
        (fun c => nativeCyclicGluedQuotientProjection_invariant W n hu P Q hn hb c⁻¹) i := by
  refine quotientCoefficientSourceIso_equivariant
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
    (structureMorphism W) (nativeCyclicGluedQuotientProjection_over W n hu P Q hn hb)
    (Spec.map (CommRingCat.ofHom f)) (projectiveCoefficientMap W f)
    (structureMorphism (W.map f)) (projectiveCoefficient_isPullback W f)
    (fun c => nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹)
    (fun c => nativeCyclicGluedQuotientProjection_invariant W n hu P Q hn hb c⁻¹)
    (fun c => nativeCyclicAmbientTranslation (W.map f) n
      (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) hn
      (cyclicCoefficientSection_basis W f P Q n hb) c⁻¹)
    ?_ (fun c => nativeCyclicAmbientTranslation_coefficient W f n P Q hn hb c⁻¹) i
  intro c
  dsimp only [nativeCyclicAmbientTranslation]
  exact (projectiveCommGroupScheme (W.map f)).cyclicBasisTranslation_over n
    (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) _ _ (c⁻¹).toAdd

#print axioms nativeCyclicCoefficientSourceIso
#print axioms nativeCyclicCoefficientSourceIso_equivariant
end VasiuICM.WeierstrassCubic
