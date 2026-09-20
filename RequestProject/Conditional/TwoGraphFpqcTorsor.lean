import RequestProject.Concrete.GlobalFpqcTorsorQuotient

/-!
# A graph-covering criterion for the global fpqc torsor datum

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.4.5: the quotient of a model by a finite group, and
  its universal property against all scheme targets.
* `Va3_src/Va3_2003.tex`, §3.2.3(2): the finite-level quotients of an integral
  canonical model and the pro-étale covers `𝓜 ⟶ 𝓜/H`.

## What is proved here

`VasiuICM.FiniteGroupQuotient.IsGlobalFpqcTorsor` asks, besides the fpqc
clauses, that the graph sections `(1, ρ γ) : 𝓜 ⟶ 𝓜 ×_Q 𝓜` be jointly
epimorphic.  This module proves that clause from a purely topological
statement — that the *ranges* of the graph sections cover `𝓜 ×_Q 𝓜` — under
the geometric hypotheses that hold for a finite étale quotient projection:

* `isOpenImmersion_torsorGraph` — the graph of an invariant automorphism is an
  open immersion as soon as the projection is formally unramified and locally
  of finite type (e.g. étale): the graph is the diagonal followed by an
  automorphism of the fibre square, and the diagonal of an unramified morphism
  is an open immersion;
* `isClosedImmersion_torsorGraph` — the same graph is a closed immersion as
  soon as the projection is separated (e.g. affine, in particular integral);
* `hom_ext_of_openImmersion_cover` — two morphisms out of a scheme covered by
  the ranges of a family of open immersions agree as soon as they agree after
  each of them;
* `isGlobalFpqcTorsor_of_graphs_cover` — the criterion: an invariant, affine,
  flat, surjective projection whose graph sections are open immersions with
  covering ranges is a global fpqc torsor, hence (by
  `isFiniteLevelQuotient_of_isGlobalFpqcTorsor`) a categorical quotient;
* `range_union_eq_univ_of_isClosed_of_dense` — the elementary topological
  principle by which the covering hypothesis is verified in practice: a closed
  set containing a dense set is everything.  In the application the dense set
  is the image of the generic fibre of the fibre square, which is smooth over
  the discrete valuation ring, and the closed set is the union of the two graph
  ranges.
-/

noncomputable section

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory Limits VasiuICM.FiniteLevel

universe u v

/-! ## 1. Graph sections are open, and closed, immersions -/

section Graphs

variable {M Q : Scheme.{u}} (π : M ⟶ Q)

/-- The automorphism of the fibre square `𝓜 ×_Q 𝓜` which twists the second
coordinate by an invariant endomorphism `φ`.  It carries the diagonal to the
graph section of `φ`. -/
def torsorTwist (φ : M ⟶ M) (h : φ ≫ π = π) : pullback π π ⟶ pullback π π :=
  pullback.lift (pullback.fst π π) (pullback.snd π π ≫ φ)
    (by rw [Category.assoc, h]; exact pullback.condition)

instance isIso_torsorTwist (φ : M ⟶ M) [IsIso φ] (h : φ ≫ π = π) :
    IsIso (torsorTwist π φ h) := by
  have hinv : inv φ ≫ π = π := by rw [IsIso.inv_comp_eq, h]
  refine ⟨torsorTwist π (inv φ) hinv, ?_, ?_⟩ <;>
  · apply pullback.hom_ext <;> simp [torsorTwist, Category.assoc]

/-- The graph section of an invariant endomorphism is the diagonal followed by
the twisting automorphism. -/
theorem diagonal_comp_torsorTwist (φ : M ⟶ M) (h : φ ≫ π = π) :
    pullback.diagonal π ≫ torsorTwist π φ h = torsorGraph π φ h := by
  apply pullback.hom_ext <;> simp [torsorTwist, torsorGraph]

/-- **The graph section of an invariant automorphism is an open immersion**
when the projection is unramified and locally of finite type — in particular
when it is étale.  This is the integral form of the statement that a finite
étale cover is, locally, a disjoint union of copies of the base. -/
theorem isOpenImmersion_torsorGraph [FormallyUnramified π] [LocallyOfFiniteType π]
    (φ : M ⟶ M) [IsIso φ] (h : φ ≫ π = π) : IsOpenImmersion (torsorGraph π φ h) := by
  rw [← diagonal_comp_torsorTwist π φ h]
  infer_instance

/-- **The graph section of an invariant automorphism is a closed immersion**
when the projection is separated — in particular when it is affine, hence when
it is integral. -/
theorem isClosedImmersion_torsorGraph [IsSeparated π]
    (φ : M ⟶ M) [IsIso φ] (h : φ ≫ π = π) : IsClosedImmersion (torsorGraph π φ h) := by
  rw [← diagonal_comp_torsorTwist π φ h]
  haveI : IsClosedImmersion (pullback.diagonal π) := IsSeparated.isClosedImmersion_diagonal
  infer_instance

/-- The range of a graph section of a separated projection is closed. -/
theorem isClosed_range_torsorGraph [IsSeparated π]
    (φ : M ⟶ M) [IsIso φ] (h : φ ≫ π = π) :
    IsClosed (Set.range (torsorGraph π φ h).base) :=
  haveI := isClosedImmersion_torsorGraph π φ h
  (Scheme.Hom.isClosedEmbedding (torsorGraph π φ h)).isClosed_range

end Graphs

/-! ## 2. Morphisms out of a scheme covered by open immersions -/

/-- **Two morphisms agreeing after every member of a covering family of open
immersions are equal.**  This is the Zariski-local nature of a morphism of
schemes, in the form used for the joint epimorphy clause of the torsor
datum. -/
theorem hom_ext_of_openImmersion_cover {P : Scheme.{u}} {ι : Type v} {X : ι → Scheme.{u}}
    (g : ∀ i, X i ⟶ P) [hoi : ∀ i, IsOpenImmersion (g i)]
    (hcov : ∀ z : P, ∃ i, z ∈ Set.range (g i).base)
    {Z : Scheme.{u}} {u₁ u₂ : P ⟶ Z} (h : ∀ i, g i ≫ u₁ = g i ≫ u₂) : u₁ = u₂ := by
  classical
  set U : ι → P.Opens := fun i => (g i).opensRange with hU
  have hcover : TopologicalSpace.IsOpenCover U := by
    refine TopologicalSpace.IsOpenCover.mk (top_unique fun z _ => ?_)
    obtain ⟨i, hi⟩ := hcov z
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  refine (P.openCoverOfIsOpenCover U hcover).hom_ext u₁ u₂ (fun i => ?_)
  show (U i).ι ≫ u₁ = (U i).ι ≫ u₂
  have he : (g i).isoOpensRange.hom ≫ (U i).ι = g i := Scheme.Hom.isoOpensRange_hom_ι (g i)
  have h2 : (g i).isoOpensRange.hom ≫ (U i).ι ≫ u₁ =
      (g i).isoOpensRange.hom ≫ (U i).ι ≫ u₂ := by
    rw [← Category.assoc, ← Category.assoc, he, h i]
  exact (cancel_epi (g i).isoOpensRange.hom).mp h2

/-! ## 3. The criterion -/

section Criterion

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **The graph-covering criterion for the global fpqc torsor datum.**

Informal source: [Va3, §3.4.5] — the quotient of a model by a finite group.

If the projection is invariant, affine, flat and surjective, and if the ranges
of the graph sections of the acting elements cover the fibre square, then the
graph sections are jointly epimorphic, so the projection is a global fpqc
torsor and hence (by `isFiniteLevelQuotient_of_isGlobalFpqcTorsor`) a
categorical quotient against all scheme targets. -/
theorem isGlobalFpqcTorsor_of_graphs_cover (ρ : HeckeAction Γ f) (H : Subgroup Γ)
    {Q : Scheme.{u}} (π : M ⟶ Q)
    (hinv : ∀ γ ∈ H, (ρ γ).toHom ≫ π = π)
    (haff : IsAffineHom π) (hflat : Flat π) (hsurj : Surjective π)
    (hoi : ∀ (γ : Γ) (hγ : γ ∈ H),
      IsOpenImmersion (torsorGraph π ((ρ γ).toHom) (hinv γ hγ)))
    (hcov : ∀ z : (pullback π π : Scheme.{u}), ∃ (γ : Γ) (hγ : γ ∈ H),
      z ∈ Set.range (torsorGraph π ((ρ γ).toHom) (hinv γ hγ)).base) :
    IsGlobalFpqcTorsor ρ H π := by
  refine ⟨hinv, haff, hflat, hsurj, ?_⟩
  intro Z u₁ u₂ hu
  haveI : ∀ i : {γ : Γ // γ ∈ H},
      IsOpenImmersion (torsorGraph π ((ρ i.1).toHom) (hinv i.1 i.2)) :=
    fun i => hoi i.1 i.2
  refine hom_ext_of_openImmersion_cover
    (fun i : {γ : Γ // γ ∈ H} => torsorGraph π ((ρ i.1).toHom) (hinv i.1 i.2))
    (fun z => ?_) (fun i => hu i.1 i.2)
  obtain ⟨γ, hγ, hz⟩ := hcov z
  exact ⟨⟨γ, hγ⟩, hz⟩

end Criterion

/-! ## 4. Verifying the covering hypothesis by density -/

/-- **A closed set containing a dense set is everything.**  In the application
the closed set is the union of the ranges of the graph sections — closed
because the projection is integral, hence separated — and the dense set is the
image of the generic fibre of the fibre square, dense because that fibre square
is smooth over the discrete valuation ring. -/
theorem eq_univ_of_isClosed_of_dense_subset {X : Type*} [TopologicalSpace X]
    {A D : Set X} (hA : IsClosed A) (hD : Dense D) (hDA : D ⊆ A) : A = Set.univ :=
  Set.eq_univ_of_univ_subset (by
    calc (Set.univ : Set X) = closure D := hD.closure_eq.symm
      _ ⊆ closure A := closure_mono hDA
      _ = A := hA.closure_eq)

end VasiuICM.FiniteGroupQuotient
