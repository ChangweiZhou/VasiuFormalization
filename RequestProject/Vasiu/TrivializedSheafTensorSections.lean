import RequestProject.Vasiu.FiniteFreeSheafTensorSections
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules

/-- A genuine finite-free sheaf trivialization produces the CANONICAL section
tensor comparison. Arbitrary source/target schemes and arbitrary morphism. -/
theorem exists_trivializedSheaf_tensor_sections {S T : Scheme.{u}} (g : T ⟶ S)
    (M : S.Modules) {ι : Type u} [Fintype ι]
    (J : M ≅ SheafOfModules.free (R := S.ringCatSheaf) ι) :
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := g.appTop.hom.toAlgebra
    ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)] Γ(M,⊤) ≃ₗ[Γ(T,⊤)]
        Γ((Scheme.Modules.pullback g).obj M,⊤),
      ∀ d s, E (d ⊗ₜ[Γ(S,⊤)] s) = d •
        (show Γ((Scheme.Modules.pullback g).obj M,⊤) from
          pullbackLocalSection g (L := M) (U := ⊤) s) := by
  classical
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  let N : S.Modules := SheafOfModules.free (R := S.ringCatSheaf) ι
  let P := (Scheme.Modules.pullback g).obj M
  let Q := (Scheme.Modules.pullback g).obj N
  letI : Algebra R D := g.appTop.hom.toAlgebra
  let ES : Γ(M,⊤) ≃ₗ[R] Γ(N,⊤) :=
    ((SheafOfModules.evaluation S.ringCatSheaf (op ⊤)).mapIso J).toLinearEquiv
  let JT : P ≅ Q := (Scheme.Modules.pullback g).mapIso J
  let ET : Γ(P,⊤) ≃ₗ[D] Γ(Q,⊤) :=
    ((SheafOfModules.evaluation T.ringCatSheaf (op ⊤)).mapIso JT).toLinearEquiv
  obtain ⟨H,hH⟩ := exists_finiteFreeSheaf_tensor_sections g ι
  let E : D ⊗[R] Γ(M,⊤) ≃ₗ[D] Γ(P,⊤) :=
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) ES).trans H).trans ET.symm
  refine ⟨E,?_⟩
  intro d s
  apply ET.injective
  change ET (ET.symm (H (d ⊗ₜ[R] ES s))) = ET (d •
    (show Γ(P,⊤) from pullbackLocalSection g (L := M) (U := ⊤) s))
  rw [ET.apply_symm_apply,hH,_root_.map_smul]
  congr 1
  change (show Γ(Q,⊤) from pullbackLocalSection g (L := N) (U := ⊤)
      (Hom.app J.hom ⊤ s)) =
    Hom.app ((Scheme.Modules.pullback g).map J.hom) ⊤
      (show Γ(P,⊤) from pullbackLocalSection g (L := M) (U := ⊤) s)
  exact pullbackLocalSection_app g J.hom s

end VasiuICM
#print axioms VasiuICM.exists_trivializedSheaf_tensor_sections
