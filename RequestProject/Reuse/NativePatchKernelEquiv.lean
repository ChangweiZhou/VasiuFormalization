import RequestProject.Reuse.NativeSpecCechPair
import RequestProject.Reuse.TwoOpenPatchModule
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM

theorem nativeRestriction_eq_iff_intersection {D : Scheme.{u}} (U V W : D.Opens)
    (hWU : W ≤ U) (hWV : W ≤ V) (hW : W = U ⊓ V)
    (s : Γ(D,U)) (t : Γ(D,V)) :
    (D.presheaf.map (homOfLE hWU).op).hom s =
      (D.presheaf.map (homOfLE hWV).op).hom t ↔
    (D.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op).hom s =
      (D.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op).hom t := by
  subst W
  rfl

variable (A : Type u) [CommRing A] (x y : A)
variable {D : Scheme.{u}} (p : D ⟶ Spec (CommRingCat.of A)) (U V : D.Opens)
variable [Module (Localization.Away x) Γ(D,U)] [Module (Localization.Away y) Γ(D,V)]
local instance patchKernelRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchKernelLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Γ(D,U)) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Γ(D,V)))

/-- Identity on the native section pairs; only the proven compatibility and scalar readbacks are used. -/
def nativePairKernelPatchEquiv
    (hc : ∀ (s : Γ(D,U)) (t : Γ(D,V)),
      e (1 ⊗ₜ[Localization.Away x] s) = 1 ⊗ₜ[Localization.Away y] t ↔
      (D.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op).hom s =
        (D.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op).hom t)
    (hx : ∀ (a : A) (s : Γ(D,U)), (algebraMap A (Localization.Away x) a) • s =
      nativeSpecSectionMap (CommRingCat.of A) p U a * s)
    (hy : ∀ (a : A) (t : Γ(D,V)), (algebraMap A (Localization.Away y) a) • t =
      nativeSpecSectionMap (CommRingCat.of A) p V a * t) :
    letI := nativeSpecSectionAlgebra (CommRingCat.of A) p U
    letI := nativeSpecSectionAlgebra (CommRingCat.of A) p V
    letI := nativeSpecSectionAlgebra (CommRingCat.of A) p (U ⊓ V)
    let K := ↥(LinearMap.ker (nativeSpecPairDifferential (CommRingCat.of A) p U V))
    let kModule : Module A K := inferInstance
    letI := Module.compHom Γ(D,U) (algebraMap A (Localization.Away x))
    letI := Module.compHom Γ(D,V) (algebraMap A (Localization.Away y))
    letI : Module A K := kModule
    K ≃ₗ[A] twoOpenPatchModule x y Γ(D,U) Γ(D,V) e := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of A) p U
  letI := nativeSpecSectionAlgebra (CommRingCat.of A) p V
  letI := nativeSpecSectionAlgebra (CommRingCat.of A) p (U ⊓ V)
  let K := ↥(LinearMap.ker (nativeSpecPairDifferential (CommRingCat.of A) p U V))
  let kModule : Module A K := inferInstance
  letI := Module.compHom Γ(D,U) (algebraMap A (Localization.Away x))
  letI := Module.compHom Γ(D,V) (algebraMap A (Localization.Away y))
  letI : Module A K := kModule
  exact {
    toFun := fun z => ⟨z.val, (hc z.val.1 z.val.2).mpr (sub_eq_zero.mp z.property)⟩
    invFun := fun z => ⟨z.val, sub_eq_zero.mpr ((hc z.val.1 z.val.2).mp z.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => by apply Subtype.ext; rfl
    map_smul' := fun a z => by
      apply Subtype.ext
      exact Prod.ext (hx a z.val.1).symm (hy a z.val.2).symm
  }
end VasiuICM
#print axioms VasiuICM.nativeRestriction_eq_iff_intersection
#print axioms VasiuICM.nativePairKernelPatchEquiv
