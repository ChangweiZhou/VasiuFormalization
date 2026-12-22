import RequestProject.Reuse.AnthropicModuleFramePullback
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Tensor presentations of pullback sections on a framed open

The forward map comes from the actual pullback-adjunction unit. A frame of
the original module on `U` and its pulled-back frame prove this map bijective.
Its value on a pure tensor is independent of the frame used in that proof.

The result works for arbitrary opens with `e ⁻¹ᵁ U = V`; in particular it
applies to the produced affine identity charts.
-/

set_option autoImplicit false
noncomputable section
universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace VasiuICM.FramedPullbackSections

variable {X S : Scheme.{u}} (e : S ⟶ X) (M : X.Modules)
  (U : X.Opens) (V : S.Opens) (hpre : e ⁻¹ᵁ U = V)

/-- The actual map on section rings, with the target open identified by `hpre`. -/
def sectionRingMap : Γ(X, U) →+* Γ(S, V) :=
  (e.app U ≫ S.presheaf.map (eqToHom hpre.symm).op).hom

/-- Scalar extension along the actual morphism on section rings. -/
def scalarAlgebra : Algebra Γ(X, U) Γ(S, V) :=
  (sectionRingMap e U V hpre).toAlgebra

/-- The actual pullback of a local section, restricted along `hpre`. -/
def pulledSection (m : Γ(M, U)) : Γ((Scheme.Modules.pullback e).obj M, V) :=
  ((Scheme.Modules.pullback e).obj M).presheaf.map (eqToHom hpre.symm).op
    (Scheme.Modules.pullbackLocalSection e m)

theorem pulledSection_add (m n : Γ(M, U)) :
    pulledSection e M U V hpre (m + n) =
      pulledSection e M U V hpre m + pulledSection e M U V hpre n := by
  simp only [pulledSection, Scheme.Modules.pullbackLocalSection_add, map_add]

theorem pulledSection_smul (c : Γ(X, U)) (m : Γ(M, U)) :
    pulledSection e M U V hpre (c • m) =
      sectionRingMap e U V hpre c • pulledSection e M U V hpre m := by
  rw [pulledSection, Scheme.Modules.pullbackLocalSection_smul,
    Scheme.Modules.map_smul]
  rfl

/-- The adjunction unit is linear after restricting target scalars through
the actual map on section rings. -/
def sectionLinearMap :
    letI : Module Γ(X, U) Γ((Scheme.Modules.pullback e).obj M, V) :=
      Module.compHom _ (sectionRingMap e U V hpre)
    Γ(M, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback e).obj M, V) := by
  letI : Module Γ(X, U) Γ((Scheme.Modules.pullback e).obj M, V) :=
    Module.compHom _ (sectionRingMap e U V hpre)
  refine
    { toFun := pulledSection e M U V hpre
      map_add' := pulledSection_add e M U V hpre
      map_smul' := ?_ }
  intro c m
  exact pulledSection_smul e M U V hpre c m

/-- The canonical tensor map induced by the actual pullback-adjunction unit. -/
def tensorMap :
    letI := scalarAlgebra e U V hpre
    Γ(S, V) ⊗[Γ(X, U)] Γ(M, U) →ₗ[Γ(S, V)]
      Γ((Scheme.Modules.pullback e).obj M, V) := by
  letI := scalarAlgebra e U V hpre
  letI : Module Γ(X, U) Γ((Scheme.Modules.pullback e).obj M, V) :=
    Module.compHom _ (sectionRingMap e U V hpre)
  letI : IsScalarTower Γ(X, U) Γ(S, V)
      Γ((Scheme.Modules.pullback e).obj M, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (sectionLinearMap e M U V hpre).liftBaseChange Γ(S, V)

@[simp]
theorem tensorMap_tmul (b : Γ(S, V)) (m : Γ(M, U)) :
    letI := scalarAlgebra e U V hpre
    tensorMap e M U V hpre (b ⊗ₜ[Γ(X, U)] m) =
      b • pulledSection e M U V hpre m := by
  letI := scalarAlgebra e U V hpre
  rfl

theorem pulledSection_isFrameOn (η : Γ(M, U)) (hη : Scheme.Modules.IsFrameOn η U) :
    Scheme.Modules.IsFrameOn (pulledSection e M U V hpre η) V := by
  exact ((hη.pullbackLocalSection e).map (eqToHom hpre.symm)).mono hpre.ge

private theorem smul_bijective_of_isFrameOn
    {Y : Scheme.{u}} {N : Y.Modules} {W : Y.Opens}
    (η : Γ(N, W)) (hη : Scheme.Modules.IsFrameOn η W) :
    Function.Bijective (fun b : Γ(Y, W) => b • η) := by
  simpa using! hη.bijective (W := W) le_rfl le_rfl

/-- The two actual frame bijections prove the canonical tensor map bijective. -/
theorem tensorMap_bijective (η : Γ(M, U)) (hη : Scheme.Modules.IsFrameOn η U) :
    letI := scalarAlgebra e U V hpre
    Function.Bijective (tensorMap e M U V hpre) := by
  letI := scalarAlgebra e U V hpre
  let a : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) η)
      (smul_bijective_of_isFrameOn η hη)
  let q : Γ(S, V) ≃ₗ[Γ(S, V)] Γ(S, V) ⊗[Γ(X, U)] Γ(M, U) :=
    (TensorProduct.AlgebraTensorModule.rid Γ(X, U) Γ(S, V) Γ(S, V)).symm ≪≫ₗ
      LinearEquiv.baseChange Γ(X, U) Γ(S, V) Γ(X, U) Γ(M, U) a
  have hq (b : Γ(S, V)) : q b = b ⊗ₜ[Γ(X, U)] η := by
    change b ⊗ₜ[Γ(X, U)] ((1 : Γ(X, U)) • η) = b ⊗ₜ[Γ(X, U)] η
    rw [one_smul]
  have htarget : Function.Bijective (fun b : Γ(S, V) =>
      b • pulledSection e M U V hpre η) :=
    smul_bijective_of_isFrameOn _ (pulledSection_isFrameOn e M U V hpre η hη)
  have hcomp : (fun b : Γ(S, V) => tensorMap e M U V hpre (q b)) =
      (fun b : Γ(S, V) => b • pulledSection e M U V hpre η) := by
    funext b
    rw [hq, tensorMap_tmul]
  have hbij : Function.Bijective (fun b : Γ(S, V) => tensorMap e M U V hpre (q b)) := by
    rw [hcomp]
    exact htarget
  constructor
  · intro x y hxy
    obtain ⟨b, rfl⟩ := q.surjective x
    obtain ⟨c, rfl⟩ := q.surjective y
    exact congrArg q (hbij.1 hxy)
  · intro n
    obtain ⟨b, hb⟩ := hbij.2 n
    exact ⟨q b, hb⟩

/-- The canonical tensor presentation of the actual pullback sections. -/
def equiv (η : Γ(M, U)) (hη : Scheme.Modules.IsFrameOn η U) :
    letI := scalarAlgebra e U V hpre
    Γ(S, V) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(S, V)]
      Γ((Scheme.Modules.pullback e).obj M, V) := by
  letI := scalarAlgebra e U V hpre
  exact LinearEquiv.ofBijective (tensorMap e M U V hpre)
    (tensorMap_bijective e M U V hpre η hη)

/-- The comparison retains the literal tensor formula for every local section. -/
@[simp]
theorem equiv_tmul (η : Γ(M, U)) (hη : Scheme.Modules.IsFrameOn η U)
    (b : Γ(S, V)) (m : Γ(M, U)) :
    letI := scalarAlgebra e U V hpre
    equiv e M U V hpre η hη (b ⊗ₜ[Γ(X, U)] m) =
      b • ((Scheme.Modules.pullback e).obj M).presheaf.map (eqToHom hpre.symm).op
        (Scheme.Modules.pullbackLocalSection e m) := by
  letI := scalarAlgebra e U V hpre
  rfl

end VasiuICM.FramedPullbackSections

#print axioms VasiuICM.FramedPullbackSections.tensorMap_bijective
#print axioms VasiuICM.FramedPullbackSections.equiv
#print axioms VasiuICM.FramedPullbackSections.equiv_tmul
