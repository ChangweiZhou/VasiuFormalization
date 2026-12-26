import RequestProject.Conditional.Va3ClopenQuotient
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Induced quotients (open item OPEN-3 of roadmap step 5)

Source: Va3, Lemma 6.2.3 (`Va2.tex` l. 4710) and Remark 3.2.15: the integral canonical model of
`(G₁,X₁,H₁)` is an open closed piece `U` of that of `(G₂,X₂,H₂)`, and its finite quotients are the
images of `U` in the finite quotients of the larger model. `U` is stable only under the stabilizer
`L` of `U` in a level `K`; the other `K`-translates of `U` are disjoint from it.

`extendInduced`: an `L`-invariant map `g : U → T` extends uniquely to a `K`-invariant map on any open
`W ⊇ U` covered by the `K`-translates of `U`, under the hypothesis that a translate meets `U` only
when the translating element lies in `L`.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (K L : Subgroup Γ) (U W : M.Opens)
  (hLU : ∀ l ∈ L, ∀ x ∈ (U : Set M), (ρ l).toHom.base x ∈ (U : Set M))
  (hL : ∀ k ∈ K, ∀ x ∈ (U : Set M), (ρ k).toHom.base x ∈ (U : Set M) → k ∈ L)
  (hcover : ∀ x ∈ (W : Set M), ∃ k ∈ K, (ρ k).toHom.base x ∈ (U : Set M))

/-- The piece of `W` sent into `U` by `k`. -/
def piece (k : K) : (W : Scheme).Opens := W.ι ⁻¹ᵁ ((ρ k.1).toHom ⁻¹ᵁ U)

include hcover in
theorem isOpenCover_piece : TopologicalSpace.IsOpenCover (piece ρ K U W) := by
  apply TopologicalSpace.IsOpenCover.mk
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, hk, hx⟩ := hcover (W.ι x) (by rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩)
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨⟨k, hk⟩, hx⟩

/-- The cover of `W` by the pieces. -/
def cover : (W : Scheme).OpenCover :=
  Scheme.openCoverOfIsOpenCover _ (piece ρ K U W) (isOpenCover_piece ρ K U W hcover)

/-- The piece, sent into `U` by `k`. -/
def toU (k : K) : (piece ρ K U W k : Scheme) ⟶ (U : Scheme) :=
  IsOpenImmersion.lift U.ι ((piece ρ K U W k).ι ≫ W.ι ≫ (ρ k.1).toHom) (by
    rintro _ ⟨z, rfl⟩
    rw [U.range_ι]
    have hz : (piece ρ K U W k).ι z ∈ ((piece ρ K U W k : (W : Scheme).Opens) : Set _) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩
    exact hz)

@[reassoc] theorem toU_ι (k : K) :
    toU ρ K U W k ≫ U.ι = (piece ρ K U W k).ι ≫ W.ι ≫ (ρ k.1).toHom :=
  IsOpenImmersion.lift_fac _ _ _

theorem mem_U_of_ι {Z : Scheme.{u}} (z : (U : Scheme)) : U.ι z ∈ (U : Set M) := by
  rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩

variable {T : Scheme.{u}} (g : (U : Scheme) ⟶ T)
  (hg : ∀ (l : Γ) (hl : l ∈ L), restrictHom ρ L U hLU hl ≫ g = g)

include hLU hL hg in
theorem compat (k k' : K) :
    pullback.fst ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
        toU ρ K U W k ≫ g =
      pullback.snd ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
        toU ρ K U W k' ≫ g := by
  set P := pullback ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k')
  by_cases hP : IsEmpty P
  · exact isInitialOfIsEmpty.hom_ext _ _
  rw [not_isEmpty_iff] at hP
  obtain ⟨y⟩ := hP
  have hcond : pullback.fst ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
      (piece ρ K U W k).ι = pullback.snd _ _ ≫ (piece ρ K U W k').ι := pullback.condition
  have hmul : (ρ k'.1).toHom ≫ (ρ (k.1 * k'.1⁻¹)).toHom = (ρ k.1).toHom := by
    rw [← AutOver.toHom_mul, ← map_mul, inv_mul_cancel_right]
  have hmor : pullback.fst ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
      toU ρ K U W k ≫ U.ι =
      pullback.snd ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
        toU ρ K U W k' ≫ U.ι ≫ (ρ (k.1 * k'.1⁻¹)).toHom := by
    rw [toU_ι, reassoc_of% (toU_ι ρ K U W k'), ← Category.assoc, hcond]
    simp only [Category.assoc, hmul]
  have hkL : k.1 * k'.1⁻¹ ∈ L := by
    have h2 : (pullback.fst ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
        toU ρ K U W k ≫ U.ι) y =
        (pullback.snd ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
          toU ρ K U W k' ≫ U.ι ≫ (ρ (k.1 * k'.1⁻¹)).toHom) y := by rw [hmor]
    simp only [Scheme.Hom.comp_apply] at h2
    apply hL _ (K.mul_mem k.2 (K.inv_mem k'.2)) _ (mem_U_of_ι U (Z := M) _)
    rw [← h2]
    exact mem_U_of_ι U (Z := M) _
  have hab : pullback.fst ((cover ρ K U W hcover).f k) ((cover ρ K U W hcover).f k') ≫
      toU ρ K U W k = (pullback.snd _ _ ≫ toU ρ K U W k') ≫ restrictHom ρ L U hLU hkL := by
    rw [← cancel_mono U.ι, Category.assoc, hmor, Category.assoc, Category.assoc, restrictHom_ι]
  rw [← Category.assoc, hab, Category.assoc, Category.assoc, hg _ hkL]

/-- The extension of an `L`-invariant map on `U` to `W`. -/
def extend : (W : Scheme) ⟶ T :=
  (cover ρ K U W hcover).glueMorphisms (fun k => toU ρ K U W k ≫ g)
    (compat ρ K L U W hLU hL hcover g hg)

@[reassoc] theorem piece_ι_extend (k : K) :
    (piece ρ K U W k).ι ≫ extend ρ K L U W hLU hL hcover g hg = toU ρ K U W k ≫ g :=
  (cover ρ K U W hcover).ι_glueMorphisms _ _ k

include hcover in
/-- Uniqueness of maps on `W` agreeing after every translate. -/
theorem hom_ext_of_pieces {Y : Scheme.{u}} (a b : (W : Scheme) ⟶ Y)
    (h : ∀ k : K, (piece ρ K U W k).ι ≫ a = (piece ρ K U W k).ι ≫ b) : a = b :=
  (cover ρ K U W hcover).hom_ext a b h

end VasiuICM.FiniteLevel.InducedQuotient


