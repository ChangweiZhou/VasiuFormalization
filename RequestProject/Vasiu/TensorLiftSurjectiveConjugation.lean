import RequestProject.Vasiu.TensorLiftCoefficientSurjective

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R B C T B' C' T' : Type u}
  [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing B'] [CommRing C'] [CommRing T']
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R B'] [Algebra R C'] [Algebra R T']

/-- Surjectivity of a tensor lift is invariant under specified coefficient-compatible
ring identifications and the two actual map squares. -/
theorem tensorLift_surjective_conjugation
    (l : B →ₐ[R] T) (r : C →ₐ[R] T)
    (l' : B' →ₐ[R] T') (r' : C' →ₐ[R] T')
    (eB : B ≃ₐ[R] B') (eC : C ≃ₐ[R] C') (eT : T ≃ₐ[R] T')
    (hl : ∀ x, eT (l x) = l' (eB x))
    (hr : ∀ x, eT (r x) = r' (eC x))
    (h : Function.Surjective (Algebra.TensorProduct.lift l' r'
      (fun _ _ => Commute.all _ _))) :
    Function.Surjective (Algebra.TensorProduct.lift l r
      (fun _ _ => Commute.all _ _)) := by
  let f := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  let g := Algebra.TensorProduct.lift l' r' (fun _ _ => Commute.all _ _)
  let e := Algebra.TensorProduct.congr eB eC
  have he : eT.toAlgHom.comp f = g.comp e.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro b c
    change eT (l b * r c) = l' (eB b) * r' (eC c)
    rw [map_mul, hl, hr]
  intro t
  obtain ⟨p,hp⟩ := h (eT t)
  refine ⟨e.symm p,eT.injective ?_⟩
  have hh := DFunLike.congr_fun he (e.symm p)
  have hh' : eT (f (e.symm p)) = g p := by
    simpa only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply] using! hh
  exact hh'.trans hp

end VasiuICM
#print axioms VasiuICM.tensorLift_surjective_conjugation
