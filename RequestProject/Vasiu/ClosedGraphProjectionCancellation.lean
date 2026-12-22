import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! A closed subscheme of X×S V whose X-coordinate is the graph of a
specified V→X has a closed projection to V. Exact graph compatibility is
required; topological containment is not substituted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X V Z S : Scheme.{u}}

theorem closedImmersion_projection_of_graph_relation
    (p : X ⟶ S) [IsSeparated p] (q : V ⟶ S)
    (c : V ⟶ X) (hc : c ≫ p = q)
    (γ : Z ⟶ pullback p q) [IsClosedImmersion γ]
    (hrel : γ ≫ pullback.fst p q = (γ ≫ pullback.snd p q) ≫ c) :
    IsClosedImmersion (γ ≫ pullback.snd p q) := by
  let s : V ⟶ pullback p q := pullback.lift c (𝟙 V) (by simpa using! hc)
  have hs : s ≫ pullback.snd p q = 𝟙 V := pullback.lift_snd _ _ _
  haveI : IsClosedImmersion (s ≫ pullback.snd p q) := by
    rw [hs]
    infer_instance
  haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s (pullback.snd p q)
  have hfac : (γ ≫ pullback.snd p q) ≫ s = γ := by
    apply pullback.hom_ext
    · simpa only [Category.assoc,s,pullback.lift_fst] using! hrel.symm
    · simp only [Category.assoc,hs,Category.comp_id]
  haveI : IsClosedImmersion ((γ ≫ pullback.snd p q) ≫ s) := by
    rw [hfac]
    infer_instance
  exact IsClosedImmersion.of_comp (γ ≫ pullback.snd p q) s

end VasiuICM
#print axioms VasiuICM.closedImmersion_projection_of_graph_relation
