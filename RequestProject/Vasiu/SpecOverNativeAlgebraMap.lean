import Mathlib.AlgebraicGeometry.AffineScheme

/-! Spec-over maps recover algebra maps for the ALREADY supplied scalar
structures. No replacement of either algebra structure occurs. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C]

def specOverNativeAlgHom (F : Spec (.of C) ⟶ Spec (.of B))
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R C))) : B →ₐ[R] C :=
  { (Spec.preimage F).hom with
    commutes' := by
      intro r
      have he : CommRingCat.ofHom (algebraMap R B) ≫ Spec.preimage F =
          CommRingCat.ofHom (algebraMap R C) := by
        apply Spec.map_injective
        simpa only [Spec.map_comp,Spec.map_preimage] using! hF
      exact congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of C => k.hom r) he }

theorem specOverNativeAlgHom_spec (F : Spec (.of C) ⟶ Spec (.of B))
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    Spec.map (CommRingCat.ofHom (specOverNativeAlgHom F hF).toRingHom) = F := by
  change Spec.map (Spec.preimage F) = F
  exact Spec.map_preimage F

theorem algHom_eq_of_spec_eq (f g : B →ₐ[R] C)
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom)) : f = g := by
  have he := Spec.map_injective h
  ext b
  exact congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of C => k.hom b) he

theorem existsUnique_nativeAlgHom_of_spec_over (F : Spec (.of C) ⟶ Spec (.of B))
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    ∃! f : B →ₐ[R] C, Spec.map (CommRingCat.ofHom f.toRingHom) = F := by
  refine ⟨specOverNativeAlgHom F hF,specOverNativeAlgHom_spec F hF,?_⟩
  intro f hf
  exact algHom_eq_of_spec_eq f _ (hf.trans (specOverNativeAlgHom_spec F hF).symm)
end VasiuICM
#print axioms VasiuICM.specOverNativeAlgHom
#print axioms VasiuICM.specOverNativeAlgHom_spec
#print axioms VasiuICM.algHom_eq_of_spec_eq
#print axioms VasiuICM.existsUnique_nativeAlgHom_of_spec_over
