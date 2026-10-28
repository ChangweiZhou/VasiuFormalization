import RequestProject.Vasiu.ModuleCoverHomGluing
import Mathlib.LinearAlgebra.Pi

/-! The literal base-linear Cech H0 equalizer.
Its modules consist of actual sections with the original p.appLE scalar
maps. The kernel is identified by native sheaf gluing, not assumed. No claim
of differential surjectivity or higher cohomological comparison is made. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM.ActualCech
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)

/-- Actual sections, with the original affine-base scalar action retained. -/
def baseSections (U : X.Opens) : ModuleCat.{u} Γ(S,⊤) := by
  letI : Module Γ(S,⊤) Γ(M,U) :=
    Module.compHom _ (p.appLE ⊤ U (by simp)).hom
  exact ModuleCat.of Γ(S,⊤) Γ(M,U)

/-- Actual sheaf restriction is linear for these literal structural actions. -/
def restrict {U V : X.Opens} (h : V ≤ U) :
    baseSections p M U →ₗ[Γ(S,⊤)] baseSections p M V where
  toFun := M.presheaf.map (homOfLE h).op
  map_add' := fun _ _ => map_add _ _ _
  map_smul' r s := by
    dsimp only [baseSections] at s ⊢
    change M.presheaf.map (homOfLE h).op
      ((p.appLE ⊤ U (by simp)).hom r • (s : Γ(M,U))) =
      (p.appLE ⊤ V (by simp)).hom r • M.presheaf.map (homOfLE h).op s
    rw [Scheme.Modules.map_smul]
    congr 1
    exact ConcreteCategory.congr_hom (p.appLE_map (by simp) (homOfLE h).op) r

variable {ι : Type v} (U : ι → X.Opens)

abbrev C0 := (i : ι) → baseSections p M (U i)
abbrev C1 := (ij : ι × ι) → baseSections p M (U ij.1 ⊓ U ij.2)

/-- Degree-zero Cech differential, first restriction minus second restriction. -/
def differential : C0 p M U →ₗ[Γ(S,⊤)] C1 p M U :=
  LinearMap.pi fun ij =>
    (restrict p M (show U ij.1 ⊓ U ij.2 ≤ U ij.1 from inf_le_left)).comp
      (LinearMap.proj ij.1) -
    (restrict p M (show U ij.1 ⊓ U ij.2 ≤ U ij.2 from inf_le_right)).comp
      (LinearMap.proj ij.2)

/-- Global sections restricted to the actual cover. -/
def restrictGlobal : baseSections p M ⊤ →ₗ[Γ(S,⊤)] C0 p M U :=
  LinearMap.pi fun i => restrict p M (show U i ≤ ⊤ from le_top)

theorem differential_restrictGlobal (s : baseSections p M ⊤) :
    differential p M U (restrictGlobal p M U s) = 0 := by
  funext ij
  change M.presheaf.map (homOfLE inf_le_left).op
      (M.presheaf.map (homOfLE (show U ij.1 ≤ ⊤ from le_top)).op s) -
    M.presheaf.map (homOfLE inf_le_right).op
      (M.presheaf.map (homOfLE (show U ij.2 ≤ ⊤ from le_top)).op s) = 0
  rw [ModuleLocalGlue.res_comp, ModuleLocalGlue.res_comp]
  exact sub_self _

def globalToKernel : baseSections p M ⊤ →ₗ[Γ(S,⊤)]
    LinearMap.ker (differential p M U) :=
  (restrictGlobal p M U).codRestrict (LinearMap.ker (differential p M U))
    (fun s => differential_restrictGlobal p M U s)

theorem globalToKernel_bijective (hcover : iSup U = ⊤) :
    Function.Bijective (globalToKernel p M U) := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  constructor
  · intro a b hab
    apply F.eq_of_locally_eq' U ⊤ (fun i => homOfLE le_top) (by rw [hcover])
    intro i
    exact congrFun (congrArg Subtype.val hab) i
  · intro c
    have hc : differential p M U c.val = 0 := c.property
    have hcompat : TopCat.Presheaf.IsCompatible F.1 U c.val := by
      intro i j
      have hij := congrFun hc (i,j)
      change M.presheaf.map (homOfLE inf_le_left).op (c.val i) -
        M.presheaf.map (homOfLE inf_le_right).op (c.val j) = 0 at hij
      exact sub_eq_zero.mp hij
    obtain ⟨z,hz,_⟩ := F.existsUnique_gluing' U ⊤
      (fun i => homOfLE le_top) (by rw [hcover]) c.val hcompat
    refine ⟨z,?_⟩
    apply Subtype.ext
    funext i
    exact hz i

/-- The actual global section module is the kernel of its actual Cech differential. -/
def globalSectionsKernelEquiv (hcover : iSup U = ⊤) :
    baseSections p M ⊤ ≃ₗ[Γ(S,⊤)] LinearMap.ker (differential p M U) :=
  LinearEquiv.ofBijective (globalToKernel p M U) (globalToKernel_bijective p M U hcover)

@[simp]
theorem globalSectionsKernelEquiv_apply (hcover : iSup U = ⊤)
    (s : baseSections p M ⊤) (i : ι) :
    (globalSectionsKernelEquiv p M U hcover s).val i =
      M.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op s := rfl

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.globalSectionsKernelEquiv
