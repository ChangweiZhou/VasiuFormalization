import RequestProject.Vasiu.AffineCoefficientSpecMap
import RequestProject.Vasiu.FlatMapFibreInjection

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (S : Scheme.{u}) [IsAffine S]
  {P Q : Type u} [AddCommGroup P] [Module Γ(S,⊤) P]
  [AddCommGroup Q] [Module Γ(S,⊤) Q]

/-- Actual geometric field tests imply the algebraic field tests needed for
prime devissage. Γ(Spec K,top) is transported by the checked R-linear
coefficient equivalence; it is not definitionally identified with K. -/
theorem rTensor_injective_of_actual_field_maps [Module.Flat Γ(S,⊤) P]
    (α : P →ₗ[Γ(S,⊤)] Q)
    (hgeom : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
        (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
      Function.Injective (α.rTensor Γ(Spec (.of K),⊤)))
    (K : Type u) [Field K] [Algebra Γ(S,⊤) K] :
    Function.Injective (α.rTensor K) := by
  let φ : Γ(S,⊤) ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap Γ(S,⊤) K)
  let g := affineCoefficientSpecMap S φ
  letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
    (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  have e : K ≃ₗ[Γ(S,⊤)] Γ(Spec (.of K),⊤) := by
    refine { toFun := (Scheme.ΓSpecIso (CommRingCat.of K)).inv
             invFun := (Scheme.ΓSpecIso (CommRingCat.of K)).hom
             left_inv := Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of K))
             right_inv := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of K))
             map_add' := fun x y => map_add (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom x y
             map_smul' := ?_ }
    intro r k
    change (Scheme.ΓSpecIso (CommRingCat.of K)).inv (r • k) =
      ((g.appLE ⊤ ⊤ (by simp)).hom r) *
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv k
    rw [Algebra.smul_def,map_mul]
    congr 1
    exact (ConcreteCategory.congr_hom (affineCoefficientSpecMap_appLE S φ) r).symm
  exact rTensor_injective_of_coefficient_embedding α e.toLinearMap e.injective (hgeom K g)

/-- Optional direct consumer, with both genuine flatness hypotheses explicit. -/
theorem flat_cokernel_of_actual_field_maps
    [IsNoetherianRing Γ(S,⊤)] [Module.Flat Γ(S,⊤) P] [Module.Flat Γ(S,⊤) Q]
    (α : P →ₗ[Γ(S,⊤)] Q)
    (hgeom : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
        (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
      Function.Injective (α.rTensor Γ(Spec (.of K),⊤))) :
    Module.Flat Γ(S,⊤) (Q ⧸ LinearMap.range α) := by
  apply flat_cokernel_of_field_injective α
  intro K _ _
  exact rTensor_injective_of_actual_field_maps S α hgeom K

end VasiuICM

#print axioms VasiuICM.rTensor_injective_of_actual_field_maps
#print axioms VasiuICM.flat_cokernel_of_actual_field_maps
