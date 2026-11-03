import RequestProject.Reuse.NativeSpecSectionScalars
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (A : CommRingCat.{u}) {D : Scheme.{u}} (p : D ⟶ Spec A)

/-- The native global coordinate ring and its original Spec-base algebra map. -/
def nativeGlobalSpecMap : Spec Γ(D,⊤) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (nativeSpecSectionMap A p ⊤))

theorem nativeGlobalSpecMap_ring_readback :
    nativeGlobalSpecMap A p =
      Spec.map ((Scheme.ΓSpecIso A).inv ≫ p.appTop) := by
  unfold nativeGlobalSpecMap nativeSpecSectionMap
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]

theorem nativeGlobalToSpec_over :
    D.toSpecΓ ≫ nativeGlobalSpecMap A p = p := by
  rw [nativeGlobalSpecMap_ring_readback, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem nativeGlobalSpecMap_finite_flat_lfp [IsNoetherianRing A]
    (h : letI := nativeSpecSectionAlgebra A p ⊤
      Module.Finite A Γ(D,⊤) ∧ Module.Free A Γ(D,⊤)) :
    IsFinite (nativeGlobalSpecMap A p) ∧ Flat (nativeGlobalSpecMap A p) ∧
      LocallyOfFinitePresentation (nativeGlobalSpecMap A p) := by
  letI := nativeSpecSectionAlgebra A p ⊤
  letI : Module.Finite A Γ(D,⊤) := h.1
  letI : Module.Free A Γ(D,⊤) := h.2
  letI : Algebra.FinitePresentation A Γ(D,⊤) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨?_, ?_, ?_⟩
  · exact (IsFinite.SpecMap_iff _).mpr (by change Module.Finite A Γ(D,⊤); infer_instance)
  · exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (by change Module.Flat A Γ(D,⊤); infer_instance)
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (by change Algebra.FinitePresentation A Γ(D,⊤); infer_instance)
end VasiuICM
#print axioms VasiuICM.nativeGlobalSpecMap
#print axioms VasiuICM.nativeGlobalSpecMap_ring_readback
#print axioms VasiuICM.nativeGlobalToSpec_over
#print axioms VasiuICM.nativeGlobalSpecMap_finite_flat_lfp
