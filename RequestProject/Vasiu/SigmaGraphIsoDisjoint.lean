import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! A literal graph coproduct isomorphism gives disjoint component ranges. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM

theorem sigmaDesc_ranges_pairwise_disjoint_of_isIso {ι : Type}
    {X Y : Scheme} (l : ι → (X ⟶ Y)) [IsIso (Sigma.desc l)] :
    Pairwise fun i j => Disjoint (Set.range (l i)) (Set.range (l j)) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
  have hι : Sigma.ι (fun _ : ι => X) i x = Sigma.ι (fun _ : ι => X) j y := by
    apply (Sigma.desc l).homeomorph.injective
    change (Sigma.ι (fun _ : ι => X) i ≫ Sigma.desc l) x =
      (Sigma.ι (fun _ : ι => X) j ≫ Sigma.desc l) y
    rw [Sigma.ι_desc, Sigma.ι_desc]
    exact hxy
  exact hij (congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : ι => X) i j x y).mp hι))

#print axioms sigmaDesc_ranges_pairwise_disjoint_of_isIso
end VasiuICM
