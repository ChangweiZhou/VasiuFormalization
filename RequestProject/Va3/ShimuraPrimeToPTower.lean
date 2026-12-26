import RequestProject.Va3.ShimuraTowerBoundary
import RequestProject.Va3.TowerInvariants

/-!
# The prime-to-`p` tower of generic Shimura varieties (inputs (T1), (T2))

The boundary `ShimuraTowerBoundary` has the finite-level varieties `Sh_H(G,X)` for full adelic levels
`H ⊆ G(𝔸_f)`. Va3 3.2.3 and 6.2.3 work with the prime-to-`p` tower: the levels `H_p × K` with a fixed
`H_p` and `K` compact open in `G(𝔸_f^p)`, and its limit `Sh(G,X)/H_p` with the `G(𝔸_f^p)`-action.

`PrimeToPShimuraTower` states these as inputs:
* (T1) a monotone map `K ↦ H_p × K` from the compact open subgroups of `Γ = G(𝔸_f^p)` to the
  compact open full adelic levels (Va3 3.2.1, 3.2.3: `H` is a fixed compact open of `G(ℚ_p)`, the
  levels are `H × H^p`);
* (T2) a scheme `M` over `Frac(O_(v))` with a `Γ`-action, whose level quotients (a
  `FiniteLevelSystem`) are identified with the boundary's `Sh_{H_p × K}(G,X)` over `Frac(O_(v))`,
  compatibly with the level changes, with `M` the limit and finite transitions. Sources: [De2, 2.1.10,
  2.7.1] (`Sh(G,X)` as the projective limit of the `Sh_K(G,X)` with its `G(𝔸_f)`-action and
  `Sh_K = Sh/K`), [Mi, Thm. 13.7 and §5] for the canonical model over `E(G,X)`, and Va3 3.2.1 for the
  quotient by `H_p`; the transitions are finite étale for neat levels ([De2, 2.1], [Mi, §5]).

From (T2), (L6'') of Va3 6.2.3 follows (`exists_app_of_invariant`); (T3), the identification of the
generic fibre of an integral model with this tower, is stated where it is used.
-/

noncomputable section

namespace VasiuICM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel

/-- **The prime-to-`p` tower of `Sh(G,X)` over `Frac(O_(v))`** (inputs (T1), (T2)). -/
structure PrimeToPShimuraTower {S : ShimuraDatumBoundary.{0}} (B : ShimuraTowerBoundary S)
    (G : AffineGroupHopf.{0, 0} ℚ) (X : S.Datum) (w : ReflexPrimeDatum (S.reflexField X))
    (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] where
  /-- (T1) The full adelic level `H_p × K`. -/
  level : CompactOpenSubgroup Γ → FiniteAdelicLevel G
  level_mono : ∀ ⦃K K' : CompactOpenSubgroup Γ⦄, K.toSubgroup ≤ K'.toSubgroup →
    (level K).subgroup ≤ (level K').subgroup
  level_isCompactOpen : ∀ K, (level K).IsCompactOpen
  /-- (T2) The limit `Sh(G,X)/H_p` over `Frac(O_(v))`. -/
  model : Scheme.{0}
  structureMorphism : model ⟶ ICMGeometry.genericBase w.localRing
  /-- Its `Γ`-action. -/
  action : HeckeAction Γ structureMorphism
  /-- Its level quotients. -/
  levels : FiniteLevelSystem action
  /-- Each level is the boundary's `Sh_{H_p × K}(G,X)`. -/
  levelIso : ∀ K, (levels K).Q ≅ (B.genericShimuraVariety G (level K) X _ w).carrier
  levelIso_over : ∀ K, (levelIso K).hom ≫
    (B.genericShimuraVariety G (level K) X _ w).structureMorphism = (levels K).structMor
  levelIso_transition : ∀ ⦃K K' : CompactOpenSubgroup Γ⦄ (h : K.toSubgroup ≤ K'.toSubgroup),
    levels.transition h ≫ (levelIso K').hom =
      (levelIso K).hom ≫ B.levelChange G X w (level_mono h)
  /-- `Sh(G,X)/H_p = lim Sh_{H_p × K}(G,X)`. -/
  isLimit : IsLimitOfAllLevels levels
  /-- The transitions are finite. -/
  transition_finite : ∀ ⦃K K' : CompactOpenSubgroup Γ⦄ (h : K.toSubgroup ≤ K'.toSubgroup),
    IsFinite (levels.transition h)

namespace PrimeToPShimuraTower

variable {S : ShimuraDatumBoundary.{0}} {B : ShimuraTowerBoundary S} {G : AffineGroupHopf.{0, 0} ℚ}
  {X : S.Datum} {w : ReflexPrimeDatum (S.reflexField X)} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (P : PrimeToPShimuraTower B G X w Γ)

/-- **(L6'') for the tower**: `K`-invariant sections of `Sh(G,X)/H_p` over the preimage of an affine
open of `Sh_{H_p × K}` come from that open. -/
theorem exists_app_of_invariant (K : CompactOpenSubgroup Γ) (Q : (P.levels K).Q.Opens)
    (hQ : IsAffineOpen Q) (b : Γ(P.model, (P.levels K).proj ⁻¹ᵁ Q))
    (hb : ∀ k, InvarianceTransfer.secMap (TowerInvariants.σT K) (P.levels K).proj
      (TowerInvariants.proj_invariantT P.levels K) k Q b = b) :
    ∃ a, (P.levels K).proj.app Q a = b :=
  TowerInvariants.exists_app_of_invariant P.levels P.isLimit P.transition_finite K Q hQ b hb

end PrimeToPShimuraTower

end VasiuICM
