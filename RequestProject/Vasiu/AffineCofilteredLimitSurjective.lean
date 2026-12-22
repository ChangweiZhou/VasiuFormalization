import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.CategoryTheory.Filtered.Connected

/-! Surjectivity of an actual cofiltered affine limit over a base. Residue
fields are used at arbitrary points; no closed-point reduction is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
attribute [local instance] IsCofiltered.isConnected
universe u
variable {I : Type u} [Category.{u} I] [IsCofiltered I]
variable {S : Scheme.{u}} (D : I ⥤ Scheme.{u})
  (t : D ⟶ (Functor.const I).obj S) (c : Cone D) (p : c.pt ⟶ S)
  (hp : ∀ i, c.π.app i ≫ t.app i = p)

private def residueLimitDiagram (s : S) : I ⥤ Scheme.{u} where
  obj i := pullback (t.app i) (S.fromSpecResidueField s)
  map {i j} f := pullback.map _ _ _ _ (D.map f) (𝟙 _) (𝟙 _)
    (by simpa using! t.naturality f) (by simp)
  map_id i := by apply pullback.hom_ext <;> simp
  map_comp f g := by apply pullback.hom_ext <;> simp [Functor.map_comp, Category.assoc]

private def residueLimitDiagramι (s : S) : residueLimitDiagram D t s ⟶ D where
  app i := pullback.fst _ _
  naturality f := by simp [residueLimitDiagram]

private def residueLimitCone (s : S) : Cone (residueLimitDiagram D t s) where
  pt := pullback p (S.fromSpecResidueField s)
  π.app i := pullback.lift (pullback.fst _ _ ≫ c.π.app i) (pullback.snd _ _)
    (by rw [Category.assoc, hp i]; exact pullback.condition)
  π.naturality {i j} f := by
    apply pullback.hom_ext <;> simp [residueLimitDiagram, Category.assoc]

private def residueLimitCone_isLimit (hc : IsLimit c) (s : S) :
    IsLimit (residueLimitCone D t c p hp s) := by
  apply isLimitOfIsPullbackOfIsConnected (residueLimitDiagramι D t s) _ c
    (show (Cones.postcompose (residueLimitDiagramι D t s)).obj
      (residueLimitCone D t c p hp s) ⟶ c from
      { hom := pullback.fst _ _
        w i := by first | rfl | simp [residueLimitCone, residueLimitDiagramι, Cones.postcompose] })
    _ hc
  intro i
  have hs : IsPullback (pullback.fst p (S.fromSpecResidueField s))
      (pullback.snd p (S.fromSpecResidueField s)) (c.π.app i ≫ t.app i)
      (S.fromSpecResidueField s) := by
    rw [hp i]
    exact IsPullback.of_hasPullback _ _
  let ht := IsPullback.of_hasPullback (t.app i) (S.fromSpecResidueField s)
  have heq : ht.lift (pullback.fst p (S.fromSpecResidueField s) ≫ c.π.app i)
      (pullback.snd p (S.fromSpecResidueField s))
      (by rw [Category.assoc, hp i]; exact pullback.condition) =
      (residueLimitCone D t c p hp s).π.app i := by
    apply pullback.hom_ext
    · simp only [IsPullback.lift_fst, residueLimitCone, pullback.lift_fst]
    · simp only [IsPullback.lift_snd, residueLimitCone, pullback.lift_snd]
  have hcart := (hs.of_bot' ht).flip
  rw [heq] at hcart
  exact hcart

/- Affine and surjective stage maps imply surjectivity of the SAME limiting
base map. No finite presentation or flatness of the limit is asserted. -/
include hp in
theorem affineCofilteredLimit_base_surjective (hc : IsLimit c)
    [∀ i, IsAffineHom (t.app i)] [∀ i, Surjective (t.app i)] : Surjective p := by
  constructor
  intro s
  let F := residueLimitDiagram D t s
  let cF := residueLimitCone D t c p hp s
  haveI (i : I) : IsAffine (F.obj i) := by
    change IsAffine (pullback (t.app i) (S.fromSpecResidueField s))
    infer_instance
  haveI {i j : I} (f : i ⟶ j) : IsAffineHom (F.map f) := inferInstance
  haveI (i : I) : CompactSpace (F.obj i) := inferInstance
  haveI (i : I) : Nonempty (F.obj i) := by
    obtain ⟨x, hx⟩ := (t.app i).surjective s
    exact ⟨((t.app i).fiberHomeo s).symm ⟨x, hx⟩⟩
  have hn : Nonempty cF.pt := Scheme.nonempty_of_isLimit F cF
    (residueLimitCone_isLimit D t c p hp hc s)
  let x : p.fiber s := Classical.choice hn
  exact ⟨p.fiberι s x, (p.fiberHomeo s x).property⟩

end VasiuICM
#print axioms VasiuICM.affineCofilteredLimit_base_surjective
