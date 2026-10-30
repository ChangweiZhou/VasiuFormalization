import RequestProject.Vasiu.FinitePresentationHomTensorMap
import RequestProject.Vasiu.FiniteModulePresentationExact

/-! Flat Hom base change for a finitely presented source, proved from an
actual finite-free presentation and native exactness. No projectivity premise. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FlatHomBaseChange
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable (P N : Type u) [AddCommGroup P] [Module R P]
  [AddCommGroup N] [Module R N]
variable [Module.Flat R S] [Module.FinitePresentation R P]

theorem homTensorMap_bijective : Function.Bijective (homTensorMap R S P N) := by
  obtain ⟨a,b,f,g,hg,hfg⟩ := exists_finiteFree_exact_presentation R P
  have hF := homTensorMap_bijective_of_finite_free R S (Fin b → R) N
  have hG := homTensorMap_bijective_of_finite_free R S (Fin a → R) N
  have hinj := LinearMap.lcomp_injective_of_surjective (S := R) (N := N) g hg
  have htinj := Module.Flat.lTensor_preserves_injective_linearMap
    (M := S) (LinearMap.lcomp R N g) hinj
  have hex := Module.Flat.lTensor_exact S
    (LinearMap.exact_lcomp_of_exact_of_surjective N hfg hg)
  constructor
  · intro x y hxy
    apply htinj
    apply hF.1
    rw [homTensorMap_precomp,homTensorMap_precomp,hxy]
  · intro φ
    obtain ⟨z,hz⟩ := hF.2 (φ.comp g)
    have hz0 : (LinearMap.lcomp R N f).lTensor S z = 0 := by
      apply hG.1
      rw [homTensorMap_precomp,hz,map_zero]
      apply LinearMap.ext
      intro x
      change φ (g (f x)) = 0
      have hzero : g (f x) = 0 := (hfg (f x)).mpr ⟨x,rfl⟩
      rw [hzero,map_zero]
    obtain ⟨w,hw⟩ := (hex z).mp hz0
    refine ⟨w,?_⟩
    apply LinearMap.lcomp_injective_of_surjective (S := S)
      (N := S ⊗[R] N) g hg
    change (homTensorMap R S P N w).comp g = φ.comp g
    rw [← homTensorMap_precomp,hw,hz]

def homTensorEquiv : S ⊗[R] (P →ₗ[R] N) ≃ₗ[S] (P →ₗ[R] S ⊗[R] N) :=
  LinearEquiv.ofBijective (homTensorMap R S P N) (homTensorMap_bijective R S P N)

@[simp] theorem homTensorEquiv_tmul (s : S) (f : P →ₗ[R] N) (x : P) :
    homTensorEquiv R S P N (s ⊗ₜ[R] f) x = s ⊗ₜ[R] f x :=
  homTensorMap_tmul R S P N s f x

end VasiuICM.FlatHomBaseChange
#print axioms VasiuICM.FlatHomBaseChange.homTensorMap_bijective
#print axioms VasiuICM.FlatHomBaseChange.homTensorEquiv_tmul
