import RequestProject.Reuse.RingHomTensorSemilinearTargetExt

noncomputable section
namespace VasiuICM
universe uA uB uC uL uT uP
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)

/-- Changing the target algebra on the existing native tensor carriers. -/
def normalTensorTargetChange :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    ringHomTensorCarrier A B f P →ₛₗ[g] ringHomTensorCarrier A C h P := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h P
  exact (normalOriginalSourceBaseChange A C h l t P e).symm.toLinearMap.comp
    ((finiteCoordinateReduction B C g l t).comp
      (normalOriginalSourceBaseChange A B f l t P e).toLinearMap)

/-- The coordinate construction is the literal coefficient-change map on pure tensors. -/
theorem normalTensorTargetChange_tmul (hgf : ∀ a, g (f a) = h a) (b : B) (v : P) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    normalTensorTargetChange A B C f g h l t P e (ringHomTensorTmul A B f P b v) =
      ringHomTensorTmul A C h P (g b) v := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h P
  apply (normalOriginalSourceBaseChange A C h l t P e).injective
  simp only [normalTensorTargetChange,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [normalOriginalSourceBaseChange_tmul,normalOriginalSourceBaseChange_tmul,
    LinearMap.map_smulₛₗ]
  congr 1
  apply Prod.ext <;> funext i
  · exact hgf ((e.symm v).1 i)
  · exact hgf ((e.symm v).2 i)


theorem normalTensorTargetChange_id :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    normalTensorTargetChange A B B f (RingHom.id B) f l t P e =
      (LinearMap.id : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  apply ringHomTensorSemilinearTarget_ext_tmul_one A B f P B (ringHomTensorCarrier A B f P) (RingHom.id B)
  intro v
  exact normalTensorTargetChange_tmul A B B f (RingHom.id B) f l t P e (fun _ => rfl) 1 v

universe uL2 uT2
variable (l2 : Type uL2) (t2 : Type uT2) [Fintype l2] [Fintype t2]
  (e2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] P)

theorem normalTensorTargetChange_coordinate_independent (hgf : ∀ a, g (f a) = h a) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    normalTensorTargetChange A B C f g h l t P e =
      normalTensorTargetChange A B C f g h l2 t2 P e2 := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h P
  apply ringHomTensorSemilinearTarget_ext_tmul_one A B f P C (ringHomTensorCarrier A C h P) g
  intro v
  rw [normalTensorTargetChange_tmul A B C f g h l t P e hgf,
    normalTensorTargetChange_tmul A B C f g h l2 t2 P e2 hgf]

universe uD
variable (D : Type uD) [CommRing D] (k : C →+* D) (j : A →+* D)

theorem normalTensorTargetChange_comp :
    letI : RingHomCompTriple g k (k.comp g) := ⟨rfl⟩
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorAddCommGroup A D j P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    letI := ringHomTensorTargetModule A D j P
    ((normalTensorTargetChange A C D h k j l t P e).comp
      (normalTensorTargetChange A B C f g h l t P e) :
      ringHomTensorCarrier A B f P →ₛₗ[k.comp g] ringHomTensorCarrier A D j P) =
      normalTensorTargetChange A B D f (k.comp g) j l t P e := by
  letI : RingHomCompTriple g k (k.comp g) := ⟨rfl⟩
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorAddCommGroup A D j P
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h P
  letI := ringHomTensorTargetModule A D j P
  apply LinearMap.ext
  intro v
  apply (normalOriginalSourceBaseChange A D j l t P e).injective
  simp only [normalTensorTargetChange,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

end VasiuICM
