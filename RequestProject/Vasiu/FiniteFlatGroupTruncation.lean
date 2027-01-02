import RequestProject.Concrete.AffineGroupMorphismProperties

/-! # Finite flat affine group schemes and `[p^n]`-truncation systems (Step 7)

Pure algebraic-group layer (no `StacksFrontier.*` imports) for finite flat and finite locally
free affine group schemes represented by commutative Hopf algebras (`AffineGroupHopf`), and
compatible inductive systems of `[p^n]`-truncations (`BT_1` and `p`-divisible group truncations)
over arbitrary commutative rings (in particular `ℤ_{(p)}`-algebras).
-/

noncomputable section

namespace VasiuICM.FiniteFlat

universe u v w

open VasiuICM AffineGroupHopf
open scoped TensorProduct

section Basic

variable {R : Type u} [CommRing R]

/-- A represented affine group scheme over `R` is **finite flat** if its coordinate algebra
is a finite and flat `R`-module. -/
def IsFiniteFlatGroup (G : AffineGroupHopf.{u, v} R) : Prop :=
  Module.Finite R G.Coord ∧ G.IsFlat

/-- A represented affine group scheme over `R` is **finite locally free** (in the affine
projective sense) if its coordinate algebra is a finite projective `R`-module. -/
def IsFiniteLocallyFreeGroup (G : AffineGroupHopf.{u, v} R) : Prop :=
  Module.Finite R G.Coord ∧ Module.Projective R G.Coord

/-- A finite locally free (finite projective) affine group scheme is finite flat. -/
theorem IsFiniteLocallyFreeGroup.toIsFiniteFlatGroup {G : AffineGroupHopf.{u, v} R}
    (h : IsFiniteLocallyFreeGroup G) : IsFiniteFlatGroup G := by
  refine ⟨h.1, ?_⟩
  haveI : Module.Projective R G.Coord := h.2
  exact Module.Flat.of_projective

/-- The finite half of `IsFiniteFlatGroup`. -/
theorem IsFiniteFlatGroup.finite {G : AffineGroupHopf.{u, v} R}
    (h : IsFiniteFlatGroup G) : Module.Finite R G.Coord :=
  h.1

/-- The flat half of `IsFiniteFlatGroup`. -/
theorem IsFiniteFlatGroup.flat {G : AffineGroupHopf.{u, v} R}
    (h : IsFiniteFlatGroup G) : G.IsFlat :=
  h.2

/-- Finite flatness of represented affine group schemes is stable under arbitrary base change. -/
theorem IsFiniteFlatGroup.baseChange {G : AffineGroupHopf.{u, v} R}
    (h : IsFiniteFlatGroup G) (S : Type w) [CommRing S] [Algebra R S] :
    IsFiniteFlatGroup (G.baseChange S) := by
  haveI : Module.Finite R G.Coord := h.1
  exact ⟨show Module.Finite S (S ⊗[R] G.Coord) from inferInstance, h.2.baseChange S⟩

/-- Finite local freeness of represented affine group schemes is stable under arbitrary base
change. -/
theorem IsFiniteLocallyFreeGroup.baseChange {G : AffineGroupHopf.{u, v} R}
    (h : IsFiniteLocallyFreeGroup G) (S : Type w) [CommRing S] [Algebra R S] :
    IsFiniteLocallyFreeGroup (G.baseChange S) := by
  haveI : Module.Finite R G.Coord := h.1
  haveI : Module.Projective R G.Coord := h.2
  exact ⟨show Module.Finite S (S ⊗[R] G.Coord) from inferInstance,
    show Module.Projective S (S ⊗[R] G.Coord) from inferInstance⟩

/-- Any affine group scheme isomorphic to a finite flat group scheme is finite flat. -/
theorem IsFiniteFlatGroup.of_isIsomorphism {G H : AffineGroupHopf.{u, v} R}
    (φ : AffineGroupHopf.Hom G H) (hφ : φ.IsIsomorphism) (hH : IsFiniteFlatGroup H) :
    IsFiniteFlatGroup G := by
  haveI : Module.Finite R H.Coord := hH.1
  haveI : Module.Flat R H.Coord := hH.2
  let e : H.Coord ≃ₗ[R] G.Coord := hφ.coordEquiv.toLinearEquiv
  exact ⟨Module.Finite.equiv e, Module.Flat.of_linearEquiv e.symm⟩

end Basic

/-- A compatible inductive system of `[p^n]`-truncations (`p`-divisible group truncations) of
finite flat affine group schemes over a commutative ring `R` (e.g. a `ℤ_{(p)}`-algebra). -/
structure TruncationSystem (R : Type u) [CommRing R] (p : ℕ) where
  /-- The height `h` of the truncation system. -/
  height : ℕ
  /-- The `n`-th truncation `G[p^n]`. -/
  obj : ℕ → AffineGroupHopf.{u, v} R
  /-- Each truncation `G[p^n]` is finite flat over `R`. -/
  finiteFlat : ∀ n, IsFiniteFlatGroup (obj n)
  /-- Transition inclusion `G[p^n] ↪ G[p^{n+1}]`. -/
  incl : ∀ n, AffineGroupHopf.Hom (obj n) (obj (n + 1))
  /-- Each transition inclusion is a closed immersion. -/
  incl_isClosedImmersion : ∀ n, (incl n).IsClosedImmersion
  /-- Multiplication-by-`p` map `[p] : G[p^{n+1}] → G[p^n]`. -/
  multP : ∀ n, AffineGroupHopf.Hom (obj (n + 1)) (obj n)
  /-- `[p]` is fppf surjective at every level. -/
  multP_isFppfSurjective : ∀ n, (multP n).IsFppfSurjective
  /-- The kernel of `[p] : G[p^{n+1}] → G[p^n]` is finite flat over `R`. -/
  multP_ker_isFiniteFlat :
    ∀ n, IsFiniteFlatGroup (AffineGroupHopf.Hom.kernel (multP n)).toAffineGroup
  /-- Compatibility of `[p]` with the transition inclusions `G[p^n] ↪ G[p^{n+1}]`. -/
  multP_comm_incl :
    ∀ n, AffineGroupHopf.Hom.comp (multP (n + 1)) (incl (n + 1)) =
      AffineGroupHopf.Hom.comp (incl n) (multP n)

namespace TruncationSystem

section GeneralUniverse

variable {R : Type u} [CommRing R] {p : ℕ} (T : TruncationSystem.{u, v} R p)

/-- The `BT_1` truncation `G[p]` extracted from a truncation system. -/
def bt1 : AffineGroupHopf.{u, v} R :=
  T.obj 1

/-- The `BT_1` truncation is finite flat over `R`. -/
theorem bt1_isFiniteFlat : IsFiniteFlatGroup T.bt1 :=
  T.finiteFlat 1

/-- At every level, the coordinate map of `[p] : G[p^{n+1}] → G[p^n]` is injective. -/
theorem multP_coord_injective (n : ℕ) :
    Function.Injective (T.multP n : (T.obj n).Coord → (T.obj (n + 1)).Coord) :=
  (T.multP_isFppfSurjective n).coord_injective

/-- At every level, the coordinate map of the transition inclusion `G[p^n] ↪ G[p^{n+1}]` is
surjective. -/
theorem incl_coord_surjective (n : ℕ) :
    Function.Surjective (T.incl n : (T.obj (n + 1)).Coord → (T.obj n).Coord) :=
  T.incl_isClosedImmersion n

end GeneralUniverse

/-- Base change of a finite flat `[p^n]`-truncation system along any `R`-algebra `S`
(in universe `u`, matching both `IsClosedImmersion.baseChange` and `IsFppfSurjective.baseChange`). -/
def baseChange {R : Type u} [CommRing R] {p : ℕ}
    (T : TruncationSystem.{u, u} R p) (S : Type u) [CommRing S] [Algebra R S]
    (hker_bc : ∀ n, IsFiniteFlatGroup
      (AffineGroupHopf.Hom.kernel ((T.multP n).baseChange S)).toAffineGroup) :
    TruncationSystem.{u, u} S p where
  height := T.height
  obj n := (T.obj n).baseChange S
  finiteFlat n := (T.finiteFlat n).baseChange S
  incl n := (T.incl n).baseChange S
  incl_isClosedImmersion n := (T.incl_isClosedImmersion n).baseChange S
  multP n := (T.multP n).baseChange S
  multP_isFppfSurjective n := (T.multP_isFppfSurjective n).baseChange S
  multP_ker_isFiniteFlat := hker_bc
  multP_comm_incl n := by
    simpa [AffineGroupHopf.Hom.comp_baseChange] using
      congrArg (AffineGroupHopf.Hom.baseChange S) (T.multP_comm_incl n)

end TruncationSystem

end VasiuICM.FiniteFlat

#print axioms VasiuICM.FiniteFlat.IsFiniteLocallyFreeGroup.toIsFiniteFlatGroup
#print axioms VasiuICM.FiniteFlat.IsFiniteFlatGroup.baseChange
#print axioms VasiuICM.FiniteFlat.TruncationSystem.bt1_isFiniteFlat
#print axioms VasiuICM.FiniteFlat.TruncationSystem.multP_coord_injective
#print axioms VasiuICM.FiniteFlat.TruncationSystem.baseChange
