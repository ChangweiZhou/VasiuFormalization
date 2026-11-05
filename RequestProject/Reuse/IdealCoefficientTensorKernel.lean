import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uT uL uN uP
variable (R : Type uR) [CommRing R] (S : Type uS) [CommRing S]
  (T : Type uT) [CommRing T] (f : R →+* S) (g : S →+* T)
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)

def coefficientReductionLinear :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    S →ₗ[R] T := by
  letI := Module.compHom S f
  letI := Module.compHom T (g.comp f)
  exact { toFun := g, map_add' := g.map_add, map_smul' := fun _ _ => g.map_mul _ _ }

def coefficientReductionTensor :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    S ⊗[R] P →ₗ[R] T ⊗[R] P := by
  letI := Module.compHom S f
  letI := Module.compHom T (g.comp f)
  exact (coefficientReductionLinear R S T f g).rTensor P

theorem coefficientReductionTensor_tmul (s : S) (x : P) :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    coefficientReductionTensor R S T f g P (s ⊗ₜ[R] x) = g s ⊗ₜ[R] x := rfl

theorem coefficientReductionTensor_coordinates :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    ∀ x : S ⊗[R] P,
    normalCoefficientTensorEquiv R T l n P e (coefficientReductionTensor R S T f g P x) =
      (fun a => g ((normalCoefficientTensorEquiv R S l n P e x).1 a),
       fun b => g ((normalCoefficientTensorEquiv R S l n P e x).2 b)) := by
  letI := Module.compHom S f
  letI := Module.compHom T (g.comp f)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]; rfl
  | tmul s x =>
    rw [coefficientReductionTensor_tmul, normalCoefficientTensorEquiv_tmul, normalCoefficientTensorEquiv_tmul]
    apply Prod.ext
    · funext a
      exact (g.map_mul _ _).symm
    · funext b
      exact (g.map_mul _ _).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl

include e in
theorem idealCoefficientTensorInclusion_range_kernel :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    letI := Module.compHom (RingHom.ker g) f;
    LinearMap.range (idealCoefficientTensorInclusion R P S f (RingHom.ker g)) =
      LinearMap.ker (coefficientReductionTensor R S T f g P) := by
  letI := Module.compHom S f
  letI := Module.compHom T (g.comp f)
  letI := Module.compHom (RingHom.ker g) f
  let ES := normalCoefficientTensorEquiv R S l n P e
  let ET := normalCoefficientTensorEquiv R T l n P e
  let EK := normalCoefficientTensorEquiv R (RingHom.ker g) l n P e
  have hc : ∀ z : (RingHom.ker g) ⊗[R] P,
      ES (idealCoefficientTensorInclusion R P S f (RingHom.ker g) z) =
        (fun a => ((EK z).1 a : S), fun b => ((EK z).2 b : S)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Submodule.coe_zero]; rfl
    | tmul k x => rfl
    | add z w hz hw => simp only [map_add, hz, hw, Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add]; rfl
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    apply ET.injective
    rw [map_zero, coefficientReductionTensor_coordinates]
    change (fun a => g ((ES _).1 a), fun b => g ((ES _).2 b)) = 0
    rw [hc]
    apply Prod.ext
    · funext a; exact ((EK z).1 a).property
    · funext b; exact ((EK z).2 b).property
  · intro x hx
    have hz := congrArg ET hx
    rw [map_zero, coefficientReductionTensor_coordinates] at hz
    let v : (l → RingHom.ker g) × (n → RingHom.ker g) :=
      (fun a => ⟨(ES x).1 a, congrArg (fun q : (l → T) × (n → T) => q.1 a) hz⟩,
       fun b => ⟨(ES x).2 b, congrArg (fun q : (l → T) × (n → T) => q.2 b) hz⟩)
    refine ⟨EK.symm v, ?_⟩
    apply ES.injective
    rw [hc, LinearEquiv.apply_symm_apply]
end VasiuICM
