import RequestProject.Vasiu.OriginalDivisorFlatPushforwardTop
import RequestProject.Vasiu.OriginalPrincipalPartsBoundaryLine

/-! An actual module-sheaf iso transports the literal
Cech differentials, first cokernel, and its descending d1, with exact app
readbacks. No abstract cohomological comparison is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ActualCech
open Scheme.Modules ArithCoh.SheafCoh
variable {X S : Scheme.{u}} (p : X ⟶ S) {M N : X.Modules}
    {ι : Type u} (U : ι → X.Opens)

def moduleIsoC0 (J : M ≅ N) : C0 p M U ≃ₗ[Γ(S,⊤)] C0 p N U :=
  LinearEquiv.piCongrRight fun i => moduleIsoBaseSectionsEquiv p J (U i)
def moduleIsoC1 (J : M ≅ N) : C1 p M U ≃ₗ[Γ(S,⊤)] C1 p N U :=
  LinearEquiv.piCongrRight fun ij => moduleIsoBaseSectionsEquiv p J (U ij.1 ⊓ U ij.2)
def moduleIsoC2 (J : M ≅ N) : C2 p M U ≃ₗ[Γ(S,⊤)] C2 p N U :=
  LinearEquiv.piCongrRight fun ijk =>
    moduleIsoBaseSectionsEquiv p J ((U ijk.1 ⊓ U ijk.2.1) ⊓ U ijk.2.2)

@[simp] theorem moduleIsoC1_apply (J : M ≅ N) (c : C1 p M U) (ij : ι × ι) :
    moduleIsoC1 p U J c ij = Hom.app J.hom (U ij.1 ⊓ U ij.2) (c ij) := rfl
@[simp] theorem moduleIsoC2_apply (J : M ≅ N) (c : C2 p M U) (ijk : ι × ι × ι) :
    moduleIsoC2 p U J c ijk = Hom.app J.hom ((U ijk.1 ⊓ U ijk.2.1) ⊓ U ijk.2.2)
      (c ijk) := rfl

theorem moduleIsoC1_differential (J : M ≅ N) (a : C0 p M U) :
    moduleIsoC1 p U J (differential p M U a) =
      differential p N U (moduleIsoC0 p U J a) := by
  funext ij
  change Hom.app J.hom _
      (M.presheaf.map (homOfLE inf_le_left).op (a ij.1) -
        M.presheaf.map (homOfLE inf_le_right).op (a ij.2)) =
    N.presheaf.map (homOfLE inf_le_left).op (Hom.app J.hom _ (a ij.1)) -
      N.presheaf.map (homOfLE inf_le_right).op (Hom.app J.hom _ (a ij.2))
  rw [map_sub,moduleHom_app_restrict,moduleHom_app_restrict]

theorem moduleIsoC2_differentialOne (J : M ≅ N) (c : C1 p M U) :
    moduleIsoC2 p U J (differentialOne p M U c) =
      differentialOne p N U (moduleIsoC1 p U J c) := by
  funext ijk
  let i := ijk.1
  let j := ijk.2.1
  let k := ijk.2.2
  change Hom.app J.hom _
      (M.presheaf.map (homOfLE (triple_le₁₂ U i j k)).op (c (i,j)) +
       M.presheaf.map (homOfLE (triple_le₂₃ U i j k)).op (c (j,k)) -
       M.presheaf.map (homOfLE (triple_le₁₃ U i j k)).op (c (i,k))) =
    N.presheaf.map (homOfLE (triple_le₁₂ U i j k)).op (Hom.app J.hom _ (c (i,j))) +
    N.presheaf.map (homOfLE (triple_le₂₃ U i j k)).op (Hom.app J.hom _ (c (j,k))) -
    N.presheaf.map (homOfLE (triple_le₁₃ U i j k)).op (Hom.app J.hom _ (c (i,k)))
  rw [map_sub,map_add,moduleHom_app_restrict,moduleHom_app_restrict,moduleHom_app_restrict]

theorem moduleIsoC1_map_range (J : M ≅ N) :
    (LinearMap.range (differential p M U)).map (moduleIsoC1 p U J).toLinearMap =
      LinearMap.range (differential p N U) := by
  ext c
  constructor
  · rintro ⟨_,⟨a,rfl⟩,ha⟩
    exact ⟨moduleIsoC0 p U J a,(moduleIsoC1_differential p U J a).symm.trans ha⟩
  · rintro ⟨a,rfl⟩
    refine ⟨differential p M U ((moduleIsoC0 p U J).symm a),
      ⟨(moduleIsoC0 p U J).symm a,rfl⟩,?_⟩
    exact (moduleIsoC1_differential p U J ((moduleIsoC0 p U J).symm a)).trans
      (congrArg (differential p N U) ((moduleIsoC0 p U J).apply_symm_apply a))

def moduleIsoFirstCokernel (J : M ≅ N) : firstCokernel p M U ≃ₗ[Γ(S,⊤)]
    firstCokernel p N U :=
  Submodule.Quotient.equiv (LinearMap.range (differential p M U))
    (LinearMap.range (differential p N U)) (moduleIsoC1 p U J) (moduleIsoC1_map_range p U J)

@[simp] theorem moduleIsoFirstCokernel_mkQ (J : M ≅ N) (c : C1 p M U) :
    moduleIsoFirstCokernel p U J ((LinearMap.range (differential p M U)).mkQ c) =
      (LinearMap.range (differential p N U)).mkQ (moduleIsoC1 p U J c) := rfl

theorem moduleIsoFirstCokernel_differential (J : M ≅ N) (c : firstCokernel p M U) :
    moduleIsoC2 p U J (firstCokernelDifferential p M U c) =
      firstCokernelDifferential p N U (moduleIsoFirstCokernel p U J c) := by
  obtain ⟨c,rfl⟩ := (LinearMap.range (differential p M U)).mkQ_surjective c
  exact moduleIsoC2_differentialOne p U J c

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.moduleIsoFirstCokernel
#print axioms VasiuICM.ActualCech.moduleIsoFirstCokernel_differential
