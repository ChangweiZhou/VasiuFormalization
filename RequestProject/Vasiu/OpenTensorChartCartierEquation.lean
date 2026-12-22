import RequestProject.Vasiu.SpecKernelGammaComparison
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Transport a literal regular kernel equation across an actual cartesian
open chart. The readback is an equality of actual sections, not an associate.
The geometric producer must derive this readback for its original appLE. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem openTensorChart_cartierEquation
    {Y Z : Scheme.{u}} {Q D : CommRingCat.{u}}
    (φ : Q ⟶ D) (e : Z ⟶ Y) [QuasiCompact e]
    (k : Spec Q ⟶ Y) [IsOpenImmersion k] (j : Spec D ⟶ Z)
    (hsq : IsPullback (Spec.map φ) j k e)
    (t : Q) (ht : t ∈ nonZeroDivisors Q) (hker : RingHom.ker φ.hom = Ideal.span {t})
    (s : Γ(Y, k ''ᵁ (⊤ : (Spec Q).Opens)))
    (hread : (Scheme.ΓSpecIso Q).hom ((k.appIso ⊤).hom s) = t) :
    s ∈ nonZeroDivisors Γ(Y, k ''ᵁ (⊤ : (Spec Q).Opens)) ∧
      e.ker.ideal ⟨k ''ᵁ ⊤, (isAffineOpen_top (Spec Q)).image_of_isOpenImmersion k⟩ =
        Ideal.span {s} := by
  let E : Γ(Y, k ''ᵁ (⊤ : (Spec Q).Opens)) ≃+* Q :=
    ((k.appIso ⊤) ≪≫ Scheme.ΓSpecIso Q).commRingCatIsoToRingEquiv
  have hs : E s = t := hread
  refine ⟨mem_nonZeroDivisors_of_injective E.injective (hs.symm ▸ ht), ?_⟩
  have hcomp := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    e (Spec.map φ) j k hsq ⟨⊤, isAffineOpen_top (Spec Q)⟩
  have hideal : e.ker.ideal
      ⟨k ''ᵁ ⊤, (isAffineOpen_top (Spec Q)).image_of_isOpenImmersion k⟩ =
      (RingHom.ker φ.hom).comap E.toRingHom := by
    ext z
    have hz := congrArg (fun I : Ideal Γ(Spec Q, ⊤) => (k.appIso ⊤).hom z ∈ I) hcomp
    rw [spec_ker_top_comparison] at hz
    simpa only [Ideal.mem_comap, Iso.hom_inv_id_apply] using! (Iff.of_eq hz.symm)
  rw [hideal, hker, ← hs]
  have hm : (Ideal.span {s}).map E.toRingHom = Ideal.span {E s} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [← hm]
  exact Ideal.comap_map_of_bijective E.toRingHom E.bijective
end VasiuICM
#print axioms VasiuICM.openTensorChart_cartierEquation
