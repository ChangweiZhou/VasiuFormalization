import RequestProject.Concrete.FiniteGroupQuotientTorsor
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Limits

/-! Recover the actual canonical tensor-product torsor isomorphism from a
proved scheme graph isomorphism, retaining both projections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R A Γ : Type) [CommRing R] [CommRing A] [Algebra R A]
  [Group Γ] [Finite Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]

private theorem torsorMap_left_component (c : Γ) :
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A)) ≫
      (CommRingCat.ofHom (torsorMap R A Γ).toRingHom) ≫
        (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Γ => A) c)) = 𝟙 (CommRingCat.of A) := by
  ext a
  change a * (c • (1 : A)) = a
  rw [smul_one, mul_one]

private theorem torsorMap_right_component (c : Γ) :
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom) ≫
      (CommRingCat.ofHom (torsorMap R A Γ).toRingHom) ≫
        (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Γ => A) c)) =
      CommRingCat.ofHom (MulSemiringAction.toAlgHom R A c).toRingHom := by
  ext a
  change (1 : A) * (c • a) = c • a
  exact one_mul _

variable (l : Γ → (Spec (CommRingCat.of A) ⟶
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))))
  (hlfst : ∀ c, l c ≫ pullback.fst _ _ = 𝟙 _)
  (hlsnd : ∀ c, l c ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (MulSemiringAction.toAlgHom R A c).toRingHom))

include hlfst hlsnd in
theorem torsorMap_spec_graphs :
    sigmaSpec (fun _ : Γ => CommRingCat.of A) ≫
      Spec.map (CommRingCat.ofHom (torsorMap R A Γ).toRingHom) ≫
        (pullbackSpecIso R A A).inv = Sigma.desc l := by
  apply Sigma.hom_ext
  intro c
  simp only [Sigma.ι_desc, ι_sigmaSpec_assoc]
  apply pullback.hom_ext
  · rw [hlfst, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst]
    rw [← Spec.map_comp, ← Spec.map_comp]
    rw [Category.assoc, torsorMap_left_component, Spec.map_id]
  · rw [hlsnd, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd]
    rw [← Spec.map_comp, ← Spec.map_comp]
    rw [Category.assoc]
    exact congrArg (fun f => Spec.map f) (torsorMap_right_component R A Γ c)

include hlfst hlsnd in
theorem torsorMap_bijective_of_graphs [IsIso (Sigma.desc l)] :
    Function.Bijective (torsorMap R A Γ) := by
  have he := torsorMap_spec_graphs R A Γ l hlfst hlsnd
  have hmap : Spec.map (CommRingCat.ofHom (torsorMap R A Γ).toRingHom) =
      inv (sigmaSpec (fun _ : Γ => CommRingCat.of A)) ≫
        Sigma.desc l ≫ (pullbackSpecIso R A A).hom := by
    rw [← he]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      IsIso.inv_hom_id_assoc]
  haveI : IsIso (Spec.map (CommRingCat.ofHom (torsorMap R A Γ).toRingHom)) := by
    rw [hmap]
    infer_instance
  haveI : IsIso (Scheme.Spec.map (CommRingCat.ofHom (torsorMap R A Γ).toRingHom).op) :=
    inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (torsorMap R A Γ).toRingHom)))
  haveI : IsIso (CommRingCat.ofHom (torsorMap R A Γ).toRingHom).op :=
    isIso_of_reflects_iso _ Scheme.Spec
  haveI : IsIso (CommRingCat.ofHom (torsorMap R A Γ).toRingHom) := isIso_of_op _
  exact (ConcreteCategory.isIso_iff_bijective
    (CommRingCat.ofHom (torsorMap R A Γ).toRingHom)).mp inferInstance

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.torsorMap_spec_graphs
#print axioms VasiuICM.FiniteGroupQuotient.torsorMap_bijective_of_graphs
