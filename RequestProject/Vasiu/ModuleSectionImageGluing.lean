import Mathlib.AlgebraicGeometry.Modules.Sheaf

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace AlgebraicGeometry.Scheme.Modules

/-- Actual section images of a map injective on every open glue. No right
exactness of sheaf evaluation is assumed. -/
theorem section_mem_range_of_cover {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) (hinj : ∀ W, Function.Injective (Hom.app φ W))
    {ι : Type v} (U : ι → X.Opens) (V : X.Opens)
    (hle : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (s : Γ(N,V))
    (hlift : ∀ i, ∃ t : Γ(M,U i), Hom.app φ (U i) t =
      N.presheaf.map (homOfLE (hle i)).op s) :
    ∃ t : Γ(M,V), Hom.app φ V t = s := by
  choose t ht using hlift
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  have hn {W Z : X.Opens} (h : W ≤ Z) (a : Γ(M,Z)) :
      Hom.app φ W (M.presheaf.map (homOfLE h).op a) =
        N.presheaf.map (homOfLE h).op (Hom.app φ Z a) :=
    ConcreteCategory.congr_hom ((Hom.mapPresheaf φ).naturality (homOfLE h).op) a
  have hr {W Z : X.Opens} (h : W ≤ Z) (hZ : Z ≤ V) :
      N.presheaf.map (homOfLE h).op
        (N.presheaf.map (homOfLE hZ).op s) =
        N.presheaf.map (homOfLE (h.trans hZ)).op s := by
    exact (ConcreteCategory.congr_hom
      (N.presheaf.map_comp (homOfLE hZ).op (homOfLE h).op) s).symm
  have hc : TopCat.Presheaf.IsCompatible F.1 U t := by
    intro i j
    apply hinj (U i ⊓ U j)
    change Hom.app φ (U i ⊓ U j) (M.presheaf.map (homOfLE inf_le_left).op (t i)) =
      Hom.app φ (U i ⊓ U j) (M.presheaf.map (homOfLE inf_le_right).op (t j))
    rw [hn, hn, ht i, ht j, hr, hr]
  obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' U V
    (fun i => homOfLE (hle i)) hcover t hc
  refine ⟨a, ?_⟩
  let G : TopCat.Sheaf Ab X := ⟨N.presheaf, N.isSheaf⟩
  apply G.eq_of_locally_eq' U V (fun i => homOfLE (hle i)) hcover
  intro i
  rw [← hn, ha i, ht i]

end AlgebraicGeometry.Scheme.Modules
#print axioms AlgebraicGeometry.Scheme.Modules.section_mem_range_of_cover
