import RequestProject.Vasiu.FiniteFreeCoordinateReadback
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules

/-- Canonical finite-free section tensor comparison with its pure-tensor
readback. It needs neither affine schemes nor a flat morphism. -/
theorem exists_finiteFreeSheaf_tensor_sections {S T : Scheme.{u}} (g : T ⟶ S)
    (ι : Type u) [Fintype ι] :
    let M : S.Modules := SheafOfModules.free (R := S.ringCatSheaf) ι
    let P := (Scheme.Modules.pullback g).obj M
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := g.appTop.hom.toAlgebra
    ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)] Γ(M,⊤) ≃ₗ[Γ(T,⊤)] Γ(P,⊤),
      ∀ d s, E (d ⊗ₜ[Γ(S,⊤)] s) = d •
        (show Γ(P,⊤) from pullbackLocalSection g (L := M) (U := ⊤) s) := by
  classical
  dsimp only
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  let M : S.Modules := SheafOfModules.free (R := S.ringCatSheaf) ι
  let N : T.Modules := SheafOfModules.free (R := T.ringCatSheaf) ι
  let P := (Scheme.Modules.pullback g).obj M
  letI : Algebra R D := g.appTop.hom.toAlgebra
  let J : P ≅ N := freePullbackIso g ι
  let ES := finiteFreeSheafSectionsEquiv S ⊤ ι
  let ET := trivializedSheafSectionsEquiv T ⊤ P J
  let C : D ⊗[R] (ι → R) ≃ₗ[D] (ι → D) :=
    (TensorProduct.piRight R D D (fun _ : ι => R)).trans
      (LinearEquiv.piCongrRight (fun _ => TensorProduct.AlgebraTensorModule.rid R D D))
  let E : D ⊗[R] Γ(M,⊤) ≃ₗ[D] Γ(P,⊤) :=
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) ES).trans C).trans ET.symm
  refine ⟨E,?_⟩
  intro d s
  apply ET.injective
  change ET (ET.symm (C (d ⊗ₜ[R] ES s))) = ET (d • (show Γ(P,⊤) from pullbackLocalSection g (L := M) (U := ⊤) s))
  rw [ET.apply_symm_apply,_root_.map_smul]
  funext i
  have hpb : ET ((show Γ(P,⊤) from pullbackLocalSection g (L := M) (U := ⊤) s)) i =
      g.appTop.hom (ES s i) := by
    change finiteFreeSheafSectionsEquiv T ⊤ ι
      (Hom.app J.hom ⊤ ((show Γ(P,⊤) from pullbackLocalSection g (L := M) (U := ⊤) s))) i = _
    rw [finiteFreeSheafSectionsEquiv_apply,finiteFreeSheafSectionsEquiv_apply]
    exact freeCoordinate_pullbackLocalSection g i ⊤ s
  simp only [C,LinearEquiv.trans_apply,TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul,LinearEquiv.piCongrRight_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul,Pi.smul_apply,hpb]
  change g.appTop.hom (ES s i) * d = d * g.appTop.hom (ES s i)
  exact mul_comm _ _

end VasiuICM
#print axioms VasiuICM.exists_finiteFreeSheaf_tensor_sections
