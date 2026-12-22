import RequestProject.Vasiu.FramedTensorChartSections
import RequestProject.Vasiu.ActualCechH0Kernel
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Canonical affine-chart section base change.
The chart is literally fst-preimage(U), not a separately chosen isomorphic
open. Both scalar actions are ActualCech.baseSections actions from appLE.
The source frame is the only sheaf hypothesis; no flatness is needed for
this affine local comparison. This does not assert global H0 base change. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.IdentityChart
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]

/-- Canonical affine pullback sections and their literal pure-tensor formula. -/
theorem exists_canonical_affine_tensor_sections
    (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    (U : X.affineOpens) (η : Γ(M,U.1)) (hη : IsFrameOn η U.1) :
    let f := CategoryTheory.Limits.pullback.fst p g
    let q := CategoryTheory.Limits.pullback.snd p g
    let P := (Scheme.Modules.pullback f).obj M
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    IsAffineOpen (f ⁻¹ᵁ U.1) ∧
      ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)] ActualCech.baseSections p M U.1
          ≃ₗ[Γ(T,⊤)] ActualCech.baseSections q P (f ⁻¹ᵁ U.1),
        ∀ (d : Γ(T,⊤)) (s : ActualCech.baseSections p M U.1),
          E (d ⊗ₜ[Γ(S,⊤)] s) =
            (q.appLE ⊤ (f ⁻¹ᵁ U.1) (by simp)).hom d •
              pullbackLocalSection f (s : Γ(M,U.1)) := by
  let f := CategoryTheory.Limits.pullback.fst p g
  let q := CategoryTheory.Limits.pullback.snd p g
  let P := (Scheme.Modules.pullback f).obj M
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  letI : IsAffineHom g := inferInstance
  letI : IsAffineHom f := by
    change IsAffineHom (CategoryTheory.Limits.pullback.fst p g)
    exact MorphismProperty.pullback_fst p g inferInstance
  refine ⟨U.2.preimage f,?_⟩
  obtain ⟨⟨O,hOaff⟩,hO₁,hO₂,hOeq,E,hE⟩ :=
    exists_framed_tensorChart_sections p g U
      ⟨⊤,isAffineOpen_top S⟩ ⟨⊤,isAffineOpen_top T⟩
      (by simp) (by simp) M η hη
  have hOeq' : O = f ⁻¹ᵁ U.1 := by
    simpa only [Scheme.Hom.preimage_top, inf_top_eq] using! hOeq
  subst O
  refine ⟨E,?_⟩
  intro d s
  have he := hE d s
  have hid : (homOfLE hO₁ : f ⁻¹ᵁ U.1 ⟶ f ⁻¹ᵁ U.1) = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [hid] at he
  rw [CategoryTheory.op_id, ((Scheme.Modules.pullback f).obj M).presheaf.map_id] at he
  exact he

end VasiuICM.IdentityChart
#print axioms VasiuICM.IdentityChart.exists_canonical_affine_tensor_sections
