import RequestProject.Reuse.NormalOriginalSourceBaseChange

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (l t l' t' : Type*) [Fintype l] [Fintype t]
  (P P' : Type*) [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')

def normalOriginalSourceMorphismReduction (g : P →ₗ[A] P') :
    ((l → B) × (t → B)) →ₗ[B] ((l' → B) × (t' → B)) :=
  ((Pi.basisFun B l).prod (Pi.basisFun B t)).constr B
    (fun i => normalOriginalSourceReduction A B r l' t' P' e'
      (g (e (((Pi.basisFun A l).prod (Pi.basisFun A t)) i))))

theorem normalOriginalSourceMorphismReduction_readback (g : P →ₗ[A] P') (v : P) :
    normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g
      (normalOriginalSourceReduction A B r l t P e v) =
      normalOriginalSourceReduction A B r l' t' P' e' (g v) := by
  have hh : (normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g).comp
      (normalOriginalSourceReduction A B r l t P e) =
      (normalOriginalSourceReduction A B r l' t' P' e').comp g := by
    apply (((Pi.basisFun A l).prod (Pi.basisFun A t)).map e).ext
    intro i
    rw [Module.Basis.map_apply]
    change normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g
      (finiteCoordinateReduction A B r l t (e.symm (e _))) = _
    rw [e.symm_apply_apply, finiteCoordinateReduction_basis]
    exact ((Pi.basisFun B l).prod (Pi.basisFun B t)).constr_basis B _ i
  exact LinearMap.congr_fun hh v

end VasiuICM
