import RequestProject.Foundations.VanDantzig
import RequestProject.Foundations.AwayAdeleTopology
import RequestProject.Concrete.AffineGroupPointsGeneratedTopology
import RequestProject.Concrete.AffineGroupPointsTopologicalGroup
import RequestProject.Conditional.FiniteLevelIntegralModels
import Mathlib.Topology.Algebra.MvPolynomial
import RequestProject.Va3.LevelPullback
import RequestProject.Concrete.RepresentedClosedImmersionTopology

set_option maxHeartbeats 1000000

/-!
# Compact open subgroups of `G(𝔸_f^{(p)})` form a basis at `1`

Va3 §2.1 uses `G(𝔸_f^{(p)})` as a locally compact totally disconnected group. For an affine group
`G` of finite type over a field `k` and a locally compact Hausdorff topological `k`-algebra `A`,
evaluation at a finite generating set of coordinates is a closed embedding `G(A) → A^s`, so `G(A)`
is locally compact and Hausdorff. With `A` totally disconnected, van Dantzig's theorem
(`Foundations.exists_compact_openSubgroup_subset`) gives compact open subgroups inside every
neighbourhood of `1`. For `A = 𝔸_f^{(p)}` this is open item OPEN-4b of roadmap step 5, used with
`CompactOpenSubgroup.exists_comap_eq` (Va3 6.2.3: every level of `G₁` is a pull-back).
-/

namespace VasiuICM.AffineGroupHopf.Points

open Topology

universe u v w

variable {k : Type u} [Field k] (G : AffineGroupHopf.{u, v} k)
  (A : Type w) [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Evaluation at a family of coordinates. -/
def evalAt {ι : Type*} (σ : ι → G.Coord) : G.Points A → (ι → A) := fun f i => f (σ i)

theorem evalAt_injective {ι : Type*} (σ : ι → G.Coord) (hσ : Algebra.adjoin k (Set.range σ) = ⊤) :
    Function.Injective (evalAt G A σ) := by
  intro f g h
  have : (Points.toAlgHom f) = (Points.toAlgHom g) := by
    apply AlgHom.ext_of_adjoin_eq_top hσ
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  exact Points.toAlgHom_injective this

theorem range_evalAt {ι : Type*} (σ : ι → G.Coord) (hσ : Algebra.adjoin k (Set.range σ) = ⊤) :
    Set.range (evalAt G A σ) =
      ⋂ P ∈ RingHom.ker (MvPolynomial.aeval (R := k) σ).toRingHom,
        {a : ι → A | MvPolynomial.aeval a P = 0} := by
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := k) σ) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hσ]
  ext a
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, rfl⟩ P hP
    have : (Points.toAlgHom f).comp (MvPolynomial.aeval σ) = MvPolynomial.aeval (evalAt G A σ f) := by
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
    rw [← this, AlgHom.comp_apply]
    change Points.toAlgHom f (MvPolynomial.aeval σ P) = 0
    rw [show MvPolynomial.aeval σ P = 0 from hP, map_zero]
  · intro ha
    let φ : G.Coord →ₐ[k] A := AlgHom.liftOfSurjective (MvPolynomial.aeval σ) hsurj
      (MvPolynomial.aeval a) (fun P hP => ha P hP)
    refine ⟨Points.ofAlgHom φ, ?_⟩
    funext i
    change φ (σ i) = a i
    have := AlgHom.liftOfSurjective_apply (MvPolynomial.aeval σ) hsurj
      (MvPolynomial.aeval a) (fun P hP => ha P hP) (MvPolynomial.X i)
    simpa using this

theorem isClosed_range_evalAt [T1Space A] {ι : Type*} (σ : ι → G.Coord)
    (hσ : Algebra.adjoin k (Set.range σ) = ⊤) : IsClosed (Set.range (evalAt G A σ)) := by
  rw [range_evalAt G A σ hσ]
  refine isClosed_biInter fun P _ => isClosed_singleton.preimage ?_
  have : (fun a : ι → A => MvPolynomial.aeval a P) =
      fun a => MvPolynomial.eval a (MvPolynomial.map (algebraMap k A) P) := by
    funext a; rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  rw [this]
  exact MvPolynomial.continuous_eval _

theorem isClosedEmbedding_evalAt [T1Space A] {ι : Type*} (σ : ι → G.Coord)
    (hσ : Algebra.adjoin k (Set.range σ) = ⊤) :
    @IsClosedEmbedding (G.Points A) (ι → A) (evaluationTopology G A) _ (evalAt G A σ) := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  refine ⟨⟨⟨?_⟩, evalAt_injective G A σ hσ⟩, isClosed_range_evalAt G A σ hσ⟩
  exact evaluationTopology_eq_induced_of_adjoin_eq_top σ hσ

theorem locallyCompactSpace_evaluationTopology [T2Space A] [LocallyCompactSpace A] :
    @LocallyCompactSpace (G.Points A) (evaluationTopology G A) := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  obtain ⟨s, hs⟩ := G.exists_finset_adjoin_eq_top
  have hσ : Algebra.adjoin k (Set.range (fun i : s => (i : G.Coord))) = ⊤ := by
    simpa using hs
  exact (isClosedEmbedding_evalAt G A (fun i : s => (i : G.Coord)) hσ).locallyCompactSpace

theorem t2Space_evaluationTopology [T2Space A] :
    @T2Space (G.Points A) (evaluationTopology G A) := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  obtain ⟨s, hs⟩ := G.exists_finset_adjoin_eq_top
  have hσ : Algebra.adjoin k (Set.range (fun i : s => (i : G.Coord))) = ⊤ := by
    simpa using hs
  exact (isClosedEmbedding_evalAt G A (fun i : s => (i : G.Coord)) hσ).isEmbedding.t2Space

/-- **Compact open subgroups form a basis at `1`** of `G(A)`, for `A` locally compact, Hausdorff
and totally disconnected. -/
theorem exists_compactOpenSubgroup_subset [T2Space A] [LocallyCompactSpace A]
    [TotallyDisconnectedSpace A] {s : Set (G.Points A)}
    (hs : s ∈ @nhds (G.Points A) (evaluationTopology G A) 1) :
    ∃ K : @FiniteLevel.CompactOpenSubgroup (G.Points A) _ (evaluationTopology G A),
      (K : Set (G.Points A)) ⊆ s := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  haveI := isTopologicalGroup_evaluationTopology G A
  haveI := t2Space_evaluationTopology G A
  haveI := locallyCompactSpace_evaluationTopology G A
  haveI := totallyDisconnectedSpace_evaluationTopology G A
  obtain ⟨H, hHo, hHc, hHs⟩ := Foundations.exists_compact_openSubgroup_subset hs
  exact ⟨⟨H, hHc, hHo⟩, hHs⟩

end VasiuICM.AffineGroupHopf.Points

namespace VasiuICM

/-- **The compact open subgroups of `G(𝔸_f^{(p)})` form a basis at `1`.** -/
theorem exists_compactOpenSubgroup_subset_away {G : AffineGroupHopf.{0, 0} ℚ} (p : ℕ)
    (hp : p.Prime) {s : Set (G.Points (RationalAwayFromPAdeleRing p hp))}
    (hs : s ∈ @nhds _ (AffineGroupHopf.Points.evaluationTopology G
      (RationalAwayFromPAdeleRing p hp)) 1) :
    ∃ K : @FiniteLevel.CompactOpenSubgroup (G.Points (RationalAwayFromPAdeleRing p hp)) _
        (AffineGroupHopf.Points.evaluationTopology G (RationalAwayFromPAdeleRing p hp)),
      (K : Set _) ⊆ s := by
  haveI := locallyCompactSpace_rationalAwayFromPAdeleRing p hp
  haveI := t2Space_rationalAwayFromPAdeleRing p hp
  haveI := totallyDisconnectedSpace_rationalAwayFromPAdeleRing p hp
  exact AffineGroupHopf.Points.exists_compactOpenSubgroup_subset G _ hs

end VasiuICM

namespace VasiuICM

open AffineGroupHopf

/-- **Va3 6.2.3, levels of an injective map.** For a closed immersion `f : G₁ → G₂` of affine groups
over `ℚ`, every compact open subgroup `K₁ ≤ G₁(𝔸_f^{(p)})` is `f⁻¹(K₂)` for a compact open subgroup
`K₂ ≤ G₂(𝔸_f^{(p)})`. So no quotient by a finite group is needed at the levels of `G₁` (open item
OPEN-4 of roadmap step 5, for `f` injective, the case Vasiu reduces to). -/
theorem exists_level_comap_eq_of_isClosedImmersion {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} (p : ℕ)
    (hp : p.Prime) {f : AffineGroupHopf.Hom G₁ G₂} (hf : f.IsClosedImmersion)
    (K₁ : @FiniteLevel.CompactOpenSubgroup (G₁.Points (RationalAwayFromPAdeleRing p hp)) _
      (Points.evaluationTopology G₁ (RationalAwayFromPAdeleRing p hp))) :
    ∃ K₂ : @FiniteLevel.CompactOpenSubgroup (G₂.Points (RationalAwayFromPAdeleRing p hp)) _
        (Points.evaluationTopology G₂ (RationalAwayFromPAdeleRing p hp)),
      (@FiniteLevel.CompactOpenSubgroup.toSubgroup _ _
          (Points.evaluationTopology G₂ (RationalAwayFromPAdeleRing p hp)) K₂).comap
          (Hom.pointsMap (A := RationalAwayFromPAdeleRing p hp) f) =
        @FiniteLevel.CompactOpenSubgroup.toSubgroup _ _
          (Points.evaluationTopology G₁ (RationalAwayFromPAdeleRing p hp)) K₁ := by
  letI : TopologicalSpace (G₁.Points (RationalAwayFromPAdeleRing p hp)) :=
    Points.evaluationTopology G₁ _
  letI : TopologicalSpace (G₂.Points (RationalAwayFromPAdeleRing p hp)) :=
    Points.evaluationTopology G₂ _
  haveI := Points.isTopologicalGroup_evaluationTopology G₁ (RationalAwayFromPAdeleRing p hp)
  haveI := Points.isTopologicalGroup_evaluationTopology G₂ (RationalAwayFromPAdeleRing p hp)
  have hind := hf.pointsMap_isInducing_evaluationTopology (A := RationalAwayFromPAdeleRing p hp)
  exact FiniteLevel.CompactOpenSubgroup.exists_comap_eq _ hind.continuous hind
    (fun s hs => exists_compactOpenSubgroup_subset_away p hp hs) K₁

end VasiuICM
