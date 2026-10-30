import RequestProject.Vasiu.ClosedRelationOfFiniteGraphCover
import RequestProject.Vasiu.FiniteEtaleOverProductCover

/-! A finite étale surjective map from a separated source, with its actual
finite graph decomposition of the kernel pair, has separated target over the
same base. The relative-diagonal pullback and fpqc product map are produced
natively. Only the graph's first projection is needed; labels may be inverse. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
variable {X Y S : Scheme.{u}} (q : X ⟶ Y) (r : Y ⟶ S)
variable [IsFinite q] [Etale q] [Surjective q] [IsSeparated (q ≫ r)]
variable {I : Type} [Finite I] (l : I → (X ⟶ pullback q q))
variable [IsIso (Sigma.desc l)]

theorem isSeparated_of_finite_graph_iso
    (hl : ∀ i, l i ≫ pullback.fst q q = 𝟙 X) : IsSeparated r := by
  let rel := pullback.mapDesc q q r
  let c := finiteEtaleOverProductMap (q ≫ r) (q ≫ r) r r q q rfl rfl
  have hs : IsPullback rel (pullback.fst q q ≫ q) c (pullback.diagonal r) :=
    (pullback_map_diagonal_isPullback q q r).flip
  letI : Mono rel := MorphismProperty.of_isPullback
    (P := MorphismProperty.monomorphisms Scheme)
    (pullback_map_diagonal_isPullback q q r)
      (show Mono (pullback.diagonal r) from inferInstance)
  let C := (AlgebraicGeometry.sigmaOpenCover (fun _ : I => X)).pushforwardIso (Sigma.desc l)
  letI : Finite C.I₀ := inferInstanceAs (Finite I)
  have hCf (i : I) : C.f i = l i := by
    simp [C]
  have hrel : rel ≫ pullback.fst (q ≫ r) (q ≫ r) = pullback.fst q q := by
    simp only [rel, pullback.mapDesc, pullback.map, pullback.lift_fst, Category.comp_id]
  apply isSeparated_of_fpqc_finite_closed_graph_relation r c rel
    (pullback.fst q q ≫ q) hs C
  intro i
  have he : (C.f i ≫ rel) ≫ pullback.fst (q ≫ r) (q ≫ r) = 𝟙 X := by
    rw [hCf, Category.assoc, hrel, hl]
  have hid : IsClosedImmersion (𝟙 X) := inferInstance
  letI : IsClosedImmersion ((C.f i ≫ rel) ≫ pullback.fst (q ≫ r) (q ≫ r)) := by
    rw [he]
    exact hid
  exact IsClosedImmersion.of_comp (C.f i ≫ rel) (pullback.fst (q ≫ r) (q ≫ r))

end VasiuICM
#print axioms VasiuICM.isSeparated_of_finite_graph_iso
