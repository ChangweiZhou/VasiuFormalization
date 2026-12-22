import RequestProject.Vasiu.OriginalFieldGlobalConstants
import RequestProject.Vasiu.ProjectiveLineTwoChartCover
import RequestProject.Vasiu.ModuleLocalHomGluing

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Compatible functions on the two WHOLE inverse-image charts of the same
map are restrictions of one original K-constant. The cover and global
constant theorem are produced from the actual geometry. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

theorem exists_global_function_of_pair
    {X : Scheme.{u}} (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (a : Γ(X,U)) (b : Γ(X,V))
    (hab : X.presheaf.map (homOfLE inf_le_left).op a =
      X.presheaf.map (homOfLE inf_le_right).op b) :
    ∃ z : Γ(X,⊤),
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op z = a ∧
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op z = b := by
  obtain ⟨z,hzU,hzV⟩ := ModuleLocalGlue.pair_glue (SheafOfModules.unit X.ringCatSheaf : X.Modules)
    (T := ⊤) (A := U) (B := V) le_top le_top
    (by rw [hcover]) a b hab
  exact ⟨z,hzU,hzV⟩

theorem original_constant_restrict
    {K : Type u} [CommRing K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (U : X.Opens) (k : K) :
    (f.constToPresheaf.app (op U)).hom k =
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
        ((f.constToPresheaf.app (op ⊤)).hom k) := by
  have h := congrArg (fun φ => φ.hom k)
    (f.constToPresheaf.naturality (homOfLE (show U ≤ ⊤ from le_top)).op)
  exact h

namespace AbelianSchemeCore

theorem exists_original_constant_of_pair
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    (U V : A.carrier.Opens) (hcover : U ⊔ V = ⊤)
    (a : Γ(A.carrier,U)) (b : Γ(A.carrier,V))
    (hab : A.carrier.presheaf.map (homOfLE inf_le_left).op a =
      A.carrier.presheaf.map (homOfLE inf_le_right).op b) :
    ∃ k : K,
      (A.hom.constToPresheaf.app (op U)).hom k = a ∧
      (A.hom.constToPresheaf.app (op V)).hom k = b := by
  obtain ⟨z,hzU,hzV⟩ := exists_global_function_of_pair U V hcover a b hab
  obtain ⟨k,hk⟩ := A.original_globalConstants_bijective.surjective z
  refine ⟨k,?_,?_⟩
  · rw [original_constant_restrict,hk]
    exact hzU
  · rw [original_constant_restrict,hk]
    exact hzV

theorem exists_original_constant_on_finite_chart_pair
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    (g : A.carrier ⟶ ProjectiveLine.P1Proj K) [IsFinite g]
    (a : Γ(A.carrier,g ⁻¹ᵁ ProjectiveLine.U₀ K))
    (b : Γ(A.carrier,g ⁻¹ᵁ ProjectiveLine.U₁ K))
    (hab : A.carrier.presheaf.map (homOfLE inf_le_left).op a =
      A.carrier.presheaf.map (homOfLE inf_le_right).op b) :
    ∃ k : K,
      (A.hom.constToPresheaf.app (op (g ⁻¹ᵁ ProjectiveLine.U₀ K))).hom k = a ∧
      (A.hom.constToPresheaf.app (op (g ⁻¹ᵁ ProjectiveLine.U₁ K))).hom k = b := by
  have hcover := (ProjectiveLine.finite_preimage_standardCharts K g).2.2
  exact A.exists_original_constant_of_pair _ _ hcover a b hab

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.exists_global_function_of_pair
#print axioms VasiuICM.original_constant_restrict
#print axioms VasiuICM.AbelianSchemeCore.exists_original_constant_on_finite_chart_pair

