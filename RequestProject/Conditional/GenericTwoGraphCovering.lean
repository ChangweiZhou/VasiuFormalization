import RequestProject.Conditional.TwoGraphFpqcTorsor
import RequestProject.Vasiu.SmoothSourceExtensionData

/-!
# The graph covering of a fibre square is a statement about the generic fibre

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): an integral canonical model is faithfully
  flat over the discrete valuation ring, so its generic fibre is dense in it.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover morphism is finite étale, so
  the graph sections of its deck group are open *and* closed immersions.

## What is proved here

For a morphism `ν : X ⟶ N` of models over `Spec O` (`O` a domain) with `X`
smooth over `O`, `ν` étale and separated, the ranges of the graph sections of a
finite family of `ν`-invariant automorphisms cover the fibre square
`X ×_N X` **as soon as they cover it on the generic fibre**.

The two inputs are:

* the graph ranges are closed, because `ν` is separated
  (`isClosed_range_torsorGraph`), so their finite union is closed;
* the image of the generic fibre of `X ×_N X` is dense, because that fibre
  square is smooth over `O`
  (`ICMGeometry.denseRange_genericFibreProj_of_smooth`);

and the generic points are handled by the canonical comparison
`genericPullbackToPullback` from the fibre square of the generic fibres, which
carries each generic graph section to the corresponding integral one
(`torsorGraph_genericPullbackToPullback`).

The conclusion `graphs_cover_of_generic_graphs_cover` is exactly the hypothesis
of the torsor criterion `isGlobalFpqcTorsor_of_graphs_cover`, so it reduces the
categorical-quotient property of an integral degree-two finite étale cover to
the same covering property of its generic fibre.
-/

noncomputable section

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory Limits ICMGeometry

variable {O : Type} [CommRing O] {X N : Scheme.{0}}
  {fX : X ⟶ baseScheme O} {fN : N ⟶ baseScheme O}

/-! ## 1. The structure morphism of the fibre square -/

/-- The structure morphism of the fibre square `X ×_N X` over `Spec O`. -/
abbrev pullbackStruct (nu : X ⟶ N) (fX : X ⟶ baseScheme O) :
    (pullback nu nu : Scheme.{0}) ⟶ baseScheme O :=
  pullback.fst nu nu ≫ fX

theorem pullback_snd_over (nu : X ⟶ N) (hover : nu ≫ fN = fX) :
    pullback.snd nu nu ≫ fX = pullbackStruct nu fX := by
  conv_lhs => rw [← hover]
  rw [← Category.assoc, ← pullback.condition, Category.assoc, hover]

/-! ## 2. The fibre square of the generic fibres maps to the generic points -/

/-- The canonical morphism from the fibre square of the generic fibres to the
integral fibre square. -/
def genericPullbackToPullback (nu : X ⟶ N) (hover : nu ≫ fN = fX) :
    (pullback (genericFibreMap nu hover) (genericFibreMap nu hover) : Scheme.{0}) ⟶
      (pullback nu nu : Scheme.{0}) :=
  pullback.lift
    (pullback.fst (genericFibreMap nu hover) (genericFibreMap nu hover) ≫ genericFibreProj fX)
    (pullback.snd (genericFibreMap nu hover) (genericFibreMap nu hover) ≫ genericFibreProj fX)
    (by
      rw [Category.assoc, Category.assoc, ← genericFibreMap_proj nu hover,
        ← Category.assoc, ← Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem genericPullbackToPullback_fst (nu : X ⟶ N) (hover : nu ≫ fN = fX) :
    genericPullbackToPullback nu hover ≫ pullback.fst nu nu =
      pullback.fst (genericFibreMap nu hover) (genericFibreMap nu hover) ≫
        genericFibreProj fX :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem genericPullbackToPullback_snd (nu : X ⟶ N) (hover : nu ≫ fN = fX) :
    genericPullbackToPullback nu hover ≫ pullback.snd nu nu =
      pullback.snd (genericFibreMap nu hover) (genericFibreMap nu hover) ≫
        genericFibreProj fX :=
  pullback.lift_snd _ _ _

/-- The generic fibre of the fibre square maps to the fibre square of the
generic fibres, compatibly with the projections to the integral fibre
square. -/
theorem exists_genericFibre_factorization (nu : X ⟶ N) (hover : nu ≫ fN = fX) :
    ∃ theta : genericFibre (pullbackStruct nu fX) ⟶
      (pullback (genericFibreMap nu hover) (genericFibreMap nu hover) : Scheme.{0}),
      theta ≫ genericPullbackToPullback nu hover =
        genericFibreProj (pullbackStruct nu fX) := by
  have hsnd : pullback.snd nu nu ≫ fX = pullbackStruct nu fX :=
    pullback_snd_over nu hover
  set u₁ : genericFibre (pullbackStruct nu fX) ⟶ genericFibre fX :=
    genericFibreMap (pullback.fst nu nu) rfl with hu₁
  set u₂ : genericFibre (pullbackStruct nu fX) ⟶ genericFibre fX :=
    genericFibreMap (pullback.snd nu nu) hsnd with hu₂
  have hcomp : u₁ ≫ genericFibreMap nu hover = u₂ ≫ genericFibreMap nu hover := by
    refine genericFibre_hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, genericFibreMap_proj nu hover, hu₁, hu₂,
        genericFibreMap_proj_assoc, genericFibreMap_proj_assoc, pullback.condition]
    · rw [Category.assoc, Category.assoc, genericFibreMap_struct nu hover, hu₁, hu₂,
        genericFibreMap_struct, genericFibreMap_struct]
  refine ⟨pullback.lift u₁ u₂ hcomp, ?_⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, genericPullbackToPullback_fst, ← Category.assoc,
      pullback.lift_fst, hu₁, genericFibreMap_proj]
  · rw [Category.assoc, genericPullbackToPullback_snd, ← Category.assoc,
      pullback.lift_snd, hu₂, genericFibreMap_proj]

/-! ## 3. Graph sections are compatible with the comparison -/

/-- The generic fibre of an invariant automorphism is invariant for the generic
fibre of the morphism. -/
theorem genericFibreMap_invariant (nu : X ⟶ N) (hover : nu ≫ fN = fX)
    (sigma : X ⟶ X) (hsigma : sigma ≫ nu = nu) (hsigmaOver : sigma ≫ fX = fX) :
    genericFibreMap sigma hsigmaOver ≫ genericFibreMap nu hover =
      genericFibreMap nu hover := by
  refine genericFibre_hom_ext ?_ ?_
  · rw [Category.assoc, genericFibreMap_proj nu hover, genericFibreMap_proj_assoc, hsigma]
  · rw [Category.assoc, genericFibreMap_struct nu hover, genericFibreMap_struct]

/-- **The comparison carries the generic graph section to the integral one.** -/
theorem torsorGraph_genericPullbackToPullback (nu : X ⟶ N) (hover : nu ≫ fN = fX)
    (sigma : X ⟶ X) (hsigma : sigma ≫ nu = nu) (hsigmaOver : sigma ≫ fX = fX) :
    torsorGraph (genericFibreMap nu hover) (genericFibreMap sigma hsigmaOver)
        (genericFibreMap_invariant nu hover sigma hsigma hsigmaOver) ≫
      genericPullbackToPullback nu hover =
        genericFibreProj fX ≫ torsorGraph nu sigma hsigma := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, genericPullbackToPullback_fst, ← Category.assoc, torsorGraph_fst,
      Category.id_comp, Category.assoc, torsorGraph_fst, Category.comp_id]
  · rw [Category.assoc, genericPullbackToPullback_snd, ← Category.assoc, torsorGraph_snd,
      Category.assoc, torsorGraph_snd, genericFibreMap_proj]

/-! ## 4. The reduction to the generic fibre -/

/-- **The graph covering of the fibre square follows from the graph covering of
the fibre square of the generic fibres.**

The union of the (finitely many) graph ranges is closed because `ν` is
separated; the image of the generic fibre of `X ×_N X` is dense because that
fibre square is smooth over the domain `O`; and the comparison morphism carries
the generic graph sections into the integral ones.  A closed set containing a
dense set is everything. -/
theorem graphs_cover_of_generic_graphs_cover [IsDomain O] (nu : X ⟶ N)
    (hover : nu ≫ fN = fX) {iota : Type} [Finite iota]
    (s : iota → (X ⟶ X)) (hiso : ∀ i, IsIso (s i))
    (hinv : ∀ i, s i ≫ nu = nu) (hoverX : ∀ i, s i ≫ fX = fX)
    (hsm : Smooth fX) (hetale : Etale nu) (hsep : IsSeparated nu)
    (hgen : ∀ w : (pullback (genericFibreMap nu hover) (genericFibreMap nu hover) : Scheme.{0}),
      ∃ i, w ∈ Set.range (torsorGraph (genericFibreMap nu hover)
        (genericFibreMap (s i) (hoverX i))
        (genericFibreMap_invariant nu hover (s i) (hinv i) (hoverX i))).base) :
    ∀ z : (pullback nu nu : Scheme.{0}),
      ∃ i, z ∈ Set.range (torsorGraph nu (s i) (hinv i)).base := by
  classical
  haveI := hetale
  haveI := hsep
  haveI := hsm
  set A : Set (pullback nu nu : Scheme.{0}) :=
    ⋃ i : iota, Set.range (torsorGraph nu (s i) (hinv i)).base with hA
  have hAclosed : IsClosed A := by
    refine isClosed_iUnion_of_finite (fun i => ?_)
    haveI := hiso i
    exact isClosed_range_torsorGraph nu (s i) (hinv i)
  have hsmP : Smooth (pullbackStruct nu fX) := by
    haveI : Etale (pullback.fst nu nu) := inferInstance
    haveI : Smooth (pullback.fst nu nu) := inferInstance
    exact inferInstanceAs (Smooth (pullback.fst nu nu ≫ fX))
  have hdense : DenseRange (genericFibreProj (pullbackStruct nu fX)).base :=
    denseRange_genericFibreProj_of_smooth _ hsmP
  obtain ⟨theta, htheta⟩ := exists_genericFibre_factorization nu hover
  have hsub : Set.range (genericFibreProj (pullbackStruct nu fX)).base ⊆ A := by
    rintro z ⟨w, rfl⟩
    obtain ⟨i, y, hy⟩ := hgen (theta.base w)
    refine Set.mem_iUnion.mpr ⟨i, ⟨(genericFibreProj fX).base y, ?_⟩⟩
    have hmap := torsorGraph_genericPullbackToPullback nu hover (s i) (hinv i) (hoverX i)
    have h1 : (genericFibreProj (pullbackStruct nu fX)).base w =
        (genericPullbackToPullback nu hover).base (theta.base w) := by
      rw [← htheta]; rfl
    rw [h1, ← hy]
    have h2 := congrArg (fun (f : _ ⟶ (pullback nu nu : Scheme.{0})) => f.base y) hmap
    simp only [Scheme.Hom.comp_apply] at h2
    exact h2.symm
  have hall := eq_univ_of_isClosed_of_dense_subset hAclosed hdense hsub
  intro z
  have hz : z ∈ A := hall ▸ Set.mem_univ z
  simpa [hA] using! hz

end VasiuICM.FiniteGroupQuotient
