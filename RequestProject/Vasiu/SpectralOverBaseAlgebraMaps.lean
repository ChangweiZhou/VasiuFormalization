import Mathlib.AlgebraicGeometry.AffineScheme

/-! Canonical scalar structures and algebra maps from literal Spec over-base
triangles. No scalar-tower or algebra-map compatibility is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]

def spectralStructureAlgebra (a : Spec (.of B) ⟶ Spec (.of R)) : Algebra R B :=
  (Spec.preimage a).hom.toAlgebra

theorem spectralOver_ringHom_commutes
    (a : Spec (.of B) ⟶ Spec (.of R)) (b : Spec (.of C) ⟶ Spec (.of R))
    (f : B →+* C) (hf : Spec.map (CommRingCat.ofHom f) ≫ a = b) (r : R) :
    f ((Spec.preimage a).hom r) = (Spec.preimage b).hom r := by
  have he : Spec.preimage a ≫ CommRingCat.ofHom f = Spec.preimage b := by
    apply Spec.map_injective
    simpa only [Spec.map_comp,Spec.map_preimage] using! hf
  exact congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of C => k.hom r) he

def spectralOverAlgHom
    (a : Spec (.of B) ⟶ Spec (.of R)) (b : Spec (.of C) ⟶ Spec (.of R))
    (f : B →+* C) (hf : Spec.map (CommRingCat.ofHom f) ≫ a = b) :
    letI := spectralStructureAlgebra a
    letI := spectralStructureAlgebra b
    B →ₐ[R] C := by
  letI := spectralStructureAlgebra a
  letI := spectralStructureAlgebra b
  exact { f with commutes' := spectralOver_ringHom_commutes a b f hf }

@[simp] theorem spectralOverAlgHom_toRingHom
    (a : Spec (.of B) ⟶ Spec (.of R)) (b : Spec (.of C) ⟶ Spec (.of R))
    (f : B →+* C) (hf : Spec.map (CommRingCat.ofHom f) ≫ a = b) :
    letI := spectralStructureAlgebra a
    letI := spectralStructureAlgebra b
    (spectralOverAlgHom a b f hf).toRingHom = f := rfl

def spectralTriangleAlgHom
    (a : Spec (.of B) ⟶ Spec (.of R)) (b : Spec (.of C) ⟶ Spec (.of R))
    (k : Spec (.of C) ⟶ Spec (.of B)) (hk : k ≫ a = b) :
    letI := spectralStructureAlgebra a
    letI := spectralStructureAlgebra b
    B →ₐ[R] C :=
  spectralOverAlgHom a b (Spec.preimage k).hom (by
    change Spec.map (Spec.preimage k) ≫ a = b
    rw [Spec.map_preimage]
    exact hk)

theorem spectralTriangleAlgHom_spec
    (a : Spec (.of B) ⟶ Spec (.of R)) (b : Spec (.of C) ⟶ Spec (.of R))
    (k : Spec (.of C) ⟶ Spec (.of B)) (hk : k ≫ a = b) :
    letI := spectralStructureAlgebra a
    letI := spectralStructureAlgebra b
    Spec.map (CommRingCat.ofHom (spectralTriangleAlgHom a b k hk).toRingHom) = k := by
  change Spec.map (Spec.preimage k) = k
  exact Spec.map_preimage k

end VasiuICM
#print axioms VasiuICM.spectralStructureAlgebra
#print axioms VasiuICM.spectralOver_ringHom_commutes
#print axioms VasiuICM.spectralOverAlgHom
#print axioms VasiuICM.spectralOverAlgHom_toRingHom
#print axioms VasiuICM.spectralTriangleAlgHom_spec
