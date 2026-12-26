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



/-!
## The induced quotient

When the `K`-translates of `U` cover `M` and a translate meets `U` only for elements of `L`, the
composite `U ⟶ M ⟶ M/K` is the quotient of `U` by `L` (Va3 6.2.3: the finite-level models of
`(G₁,X₁)` are the images of `U` in those of `(G₂,X₂)`).
-/

namespace VasiuICM.FiniteLevel.InducedQuotient.Ambient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (K L : Subgroup Γ) (U : M.Opens)
  (hLU : ∀ l ∈ L, ∀ x ∈ (U : Set M), (ρ l).toHom.base x ∈ (U : Set M))
  (hL : ∀ k ∈ K, ∀ x ∈ (U : Set M), (ρ k).toHom.base x ∈ (U : Set M) → k ∈ L)
  (hcover : ∀ x : M, ∃ k ∈ K, (ρ k).toHom.base x ∈ (U : Set M))

/-- The part of `M` sent into `U` by `k`. -/
def piece (k : K) : M.Opens := (ρ k.1).toHom ⁻¹ᵁ U

include hcover in
theorem isOpenCover_piece : TopologicalSpace.IsOpenCover (piece ρ K U) := by
  apply TopologicalSpace.IsOpenCover.mk
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, hk, hx⟩ := hcover x
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨⟨k, hk⟩, hx⟩

/-- The cover of `M` by the pieces. -/
def cover : M.OpenCover :=
  Scheme.openCoverOfIsOpenCover _ (piece ρ K U) (isOpenCover_piece ρ K U hcover)

theorem mem_U_of_ι (z : (U : Scheme)) : U.ι z ∈ (U : Set M) := by
  rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩

/-- The piece, sent into `U` by `k`. -/
def toU (k : K) : (piece ρ K U k : Scheme) ⟶ (U : Scheme) :=
  IsOpenImmersion.lift U.ι ((piece ρ K U k).ι ≫ (ρ k.1).toHom) (by
    rintro _ ⟨z, rfl⟩
    rw [U.range_ι]
    exact mem_U_of_ι (piece ρ K U k) z)

@[reassoc] theorem toU_ι (k : K) :
    toU ρ K U k ≫ U.ι = (piece ρ K U k).ι ≫ (ρ k.1).toHom :=
  IsOpenImmersion.lift_fac _ _ _

variable {T : Scheme.{u}} (g : (U : Scheme) ⟶ T)
  (hg : ∀ (l : Γ) (hl : l ∈ L), restrictHom ρ L U hLU hl ≫ g = g)

include hLU hL hg in
theorem compat (k k' : K) :
    pullback.fst ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫ toU ρ K U k ≫ g =
      pullback.snd ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫
        toU ρ K U k' ≫ g := by
  set P := pullback ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k')
  by_cases hP : IsEmpty P
  · exact isInitialOfIsEmpty.hom_ext _ _
  rw [not_isEmpty_iff] at hP
  obtain ⟨y⟩ := hP
  have hcond : pullback.fst ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫
      (piece ρ K U k).ι = pullback.snd _ _ ≫ (piece ρ K U k').ι := pullback.condition
  have hmul : (ρ k'.1).toHom ≫ (ρ (k.1 * k'.1⁻¹)).toHom = (ρ k.1).toHom := by
    rw [← AutOver.toHom_mul, ← map_mul, inv_mul_cancel_right]
  have hmor : pullback.fst ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫
      toU ρ K U k ≫ U.ι =
      pullback.snd ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫
        toU ρ K U k' ≫ U.ι ≫ (ρ (k.1 * k'.1⁻¹)).toHom := by
    rw [toU_ι, reassoc_of% (toU_ι ρ K U k'), ← Category.assoc, hcond]
    simp only [Category.assoc, hmul]
  have hkL : k.1 * k'.1⁻¹ ∈ L := by
    have h2 : (pullback.fst ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫
        toU ρ K U k ≫ U.ι) y =
        (pullback.snd ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫
          toU ρ K U k' ≫ U.ι ≫ (ρ (k.1 * k'.1⁻¹)).toHom) y := by rw [hmor]
    simp only [Scheme.Hom.comp_apply] at h2
    apply hL _ (K.mul_mem k.2 (K.inv_mem k'.2)) _ (mem_U_of_ι U _)
    rw [← h2]
    exact mem_U_of_ι U _
  have hab : pullback.fst ((cover ρ K U hcover).f k) ((cover ρ K U hcover).f k') ≫
      toU ρ K U k = (pullback.snd _ _ ≫ toU ρ K U k') ≫ restrictHom ρ L U hLU hkL := by
    rw [← cancel_mono U.ι, Category.assoc, hmor, Category.assoc, Category.assoc, restrictHom_ι]
  rw [← Category.assoc, hab, Category.assoc, Category.assoc, hg _ hkL]

/-- The extension of an `L`-invariant map on `U` to `M`. -/
def extend : M ⟶ T :=
  (cover ρ K U hcover).glueMorphisms (fun k => toU ρ K U k ≫ g)
    (compat ρ K L U hLU hL hcover g hg)

@[reassoc] theorem piece_ι_extend (k : K) :
    (piece ρ K U k).ι ≫ extend ρ K L U hLU hL hcover g hg = toU ρ K U k ≫ g :=
  (cover ρ K U hcover).ι_glueMorphisms _ _ k

include hcover in
theorem hom_ext_of_pieces {Y : Scheme.{u}} (a b : M ⟶ Y)
    (h : ∀ k : K, (piece ρ K U k).ι ≫ a = (piece ρ K U k).ι ≫ b) : a = b :=
  (cover ρ K U hcover).hom_ext a b h

/-- The extension restricts to `g` on `U`. -/
theorem ι_extend : U.ι ≫ extend ρ K L U hLU hL hcover g hg = g := by
  have hsub : Set.range U.ι ⊆ Set.range (piece ρ K U ⟨1, K.one_mem⟩).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (ρ (1 : Γ)).toHom.base (U.ι z) ∈ (U : Set M)
    rw [map_one, AutOver.toHom_one]
    exact mem_U_of_ι U z
  let i := IsOpenImmersion.lift (piece ρ K U ⟨1, K.one_mem⟩).ι U.ι hsub
  have hi : i ≫ (piece ρ K U ⟨1, K.one_mem⟩).ι = U.ι := IsOpenImmersion.lift_fac _ _ _
  have hi' : i ≫ toU ρ K U ⟨1, K.one_mem⟩ = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, toU_ι, ← Category.assoc, hi]
    simp [map_one, AutOver.toHom_one]
  rw [← hi, Category.assoc, piece_ι_extend, ← Category.assoc, hi', Category.id_comp]

include hLU hL hg in
/-- The extension is `K`-invariant. -/
theorem extend_invariant (k₀ : Γ) (hk₀ : k₀ ∈ K) :
    (ρ k₀).toHom ≫ extend ρ K L U hLU hL hcover g hg = extend ρ K L U hLU hL hcover g hg := by
  apply hom_ext_of_pieces ρ K U hcover
  intro k
  set k' : K := ⟨k.1 * k₀⁻¹, K.mul_mem k.2 (K.inv_mem hk₀)⟩
  have hmul : (ρ k₀).toHom ≫ (ρ k'.1).toHom = (ρ k.1).toHom := by
    rw [← AutOver.toHom_mul, ← map_mul, inv_mul_cancel_right]
  have hsub : Set.range ((piece ρ K U k).ι ≫ (ρ k₀).toHom) ⊆
      Set.range (piece ρ K U k').ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (ρ k'.1).toHom.base (((piece ρ K U k).ι ≫ (ρ k₀).toHom) z) ∈ (U : Set M)
    rw [← Scheme.Hom.comp_apply, Category.assoc, hmul]
    exact mem_U_of_ι (piece ρ K U k) z
  let j := IsOpenImmersion.lift (piece ρ K U k').ι ((piece ρ K U k).ι ≫ (ρ k₀).toHom) hsub
  have hj : j ≫ (piece ρ K U k').ι = (piece ρ K U k).ι ≫ (ρ k₀).toHom :=
    IsOpenImmersion.lift_fac _ _ _
  have hjU : j ≫ toU ρ K U k' = toU ρ K U k := by
    rw [← cancel_mono U.ι, Category.assoc, toU_ι, ← Category.assoc, hj, Category.assoc, hmul,
      toU_ι]
  rw [← Category.assoc, ← hj, Category.assoc, piece_ι_extend, ← Category.assoc, hjU,
    piece_ι_extend]

include hcover hL in
/-- **The induced quotient.** With `L ≤ K`, `U ⟶ M ⟶ M/K` is the quotient of `U` by `L`. -/
theorem isQuotient_induced (hLK : L ≤ K) {Q : Scheme.{u}} {π : M ⟶ Q}
    (hπ : IsFiniteLevelQuotient ρ K π) :
    IsFiniteLevelQuotient (restrictAction ρ L U hLU) ⊤ (U.ι ≫ π) where
  invariant γ _ := by
    rw [← Category.assoc, restrictAction_ι, Category.assoc, hπ.invariant γ.1 (hLK γ.2)]
  universal T g hg := by
    have hg' : ∀ (l : Γ) (hl : l ∈ L), restrictHom ρ L U hLU hl ≫ g = g :=
      fun l hl => hg ⟨l, hl⟩ trivial
    refine ⟨hπ.desc (extend ρ K L U hLU hL hcover g hg')
      (extend_invariant ρ K L U hLU hL hcover g hg'), ?_, ?_⟩
    · simp only [Category.assoc, IsFiniteLevelQuotient.proj_desc]
      exact ι_extend ρ K L U hLU hL hcover g hg'
    · intro h hh
      apply hπ.hom_ext
      rw [IsFiniteLevelQuotient.proj_desc]
      apply hom_ext_of_pieces ρ K U hcover
      intro k
      rw [piece_ι_extend, ← reassoc_of% (hπ.invariant k.1 k.2),
        ← reassoc_of% (toU_ι ρ K U k)]
      simp only [Category.assoc] at hh ⊢
      rw [hh]

end VasiuICM.FiniteLevel.InducedQuotient.Ambient

/-!
## The induced quotient inside a stable closed open piece

`W` is a `K`-stable closed open piece of `M` covered by the `K`-translates of `U ⊆ W`. Its image
`V ⊆ M/K` is the quotient of `W` by `K` (`ClopenQuotient.isQuotient_p`), and `U ⟶ W ⟶ V` is the
quotient of `U` by `L`. So the finite-level model of `U` is the closed open piece `V` of `M/K`.
-/

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (K L : Subgroup Γ) (U W : M.Opens)
  (hLU : ∀ l ∈ L, ∀ x ∈ (U : Set M), (ρ l).toHom.base x ∈ (U : Set M))
  (hL : ∀ k ∈ K, ∀ x ∈ (U : Set M), (ρ k).toHom.base x ∈ (U : Set M) → k ∈ L)
  (hcover : ∀ x ∈ (W : Set M), ∃ k ∈ K, (ρ k).toHom.base x ∈ (U : Set M))
  (hWc : IsClosed (W : Set M))
  (hW : ∀ γ ∈ K, ∀ x ∈ (W : Set M), (ρ γ).toHom.base x ∈ (W : Set M))
  (hUW : U ≤ W)

include hUW in
theorem range_U_subset_W : Set.range U.ι ⊆ Set.range W.ι := by
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hUW

/-- `U` inside `W`. -/
def iU : (U : Scheme) ⟶ (W : Scheme) := IsOpenImmersion.lift W.ι U.ι (range_U_subset_W U W hUW)

@[reassoc] theorem iU_ι : iU U W hUW ≫ W.ι = U.ι := IsOpenImmersion.lift_fac _ _ _

variable {T : Scheme.{u}} (g : (U : Scheme) ⟶ T)
  (hg : ∀ (l : Γ) (hl : l ∈ L), restrictHom ρ L U hLU hl ≫ g = g)

include hW in
@[reassoc] theorem piece_ι_restrictHom (k : K) :
    (piece ρ K U W k).ι ≫ restrictHom ρ K W hW k.2 =
      toU ρ K U W k ≫ iU U W hUW := by
  rw [← cancel_mono W.ι, Category.assoc, restrictHom_ι, Category.assoc, iU_ι, toU_ι]

theorem iU_extend : iU U W hUW ≫ extend ρ K L U W hLU hL hcover g hg = g := by
  have hsub : Set.range (iU U W hUW) ⊆ Set.range (piece ρ K U W ⟨1, K.one_mem⟩).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (ρ (1 : Γ)).toHom.base (W.ι (iU U W hUW z)) ∈ (U : Set M)
    rw [map_one, AutOver.toHom_one, ← Scheme.Hom.comp_apply, Category.comp_id,
      ← Scheme.Hom.comp_apply, iU_ι]
    exact Ambient.mem_U_of_ι U z
  let i := IsOpenImmersion.lift (piece ρ K U W ⟨1, K.one_mem⟩).ι (iU U W hUW) hsub
  have hi : i ≫ (piece ρ K U W ⟨1, K.one_mem⟩).ι = iU U W hUW := IsOpenImmersion.lift_fac _ _ _
  have hi' : i ≫ toU ρ K U W ⟨1, K.one_mem⟩ = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, toU_ι, ← Category.assoc, ← Category.assoc, hi, iU_ι]
    simp [map_one, AutOver.toHom_one]
  rw [← hi, Category.assoc, piece_ι_extend, ← Category.assoc, hi', Category.id_comp]

include hW in
theorem extend_invariant (k₀ : Γ) (hk₀ : k₀ ∈ K) :
    restrictHom ρ K W hW hk₀ ≫ extend ρ K L U W hLU hL hcover g hg =
      extend ρ K L U W hLU hL hcover g hg := by
  apply hom_ext_of_pieces ρ K U W hcover
  intro k
  set k' : K := ⟨k.1 * k₀⁻¹, K.mul_mem k.2 (K.inv_mem hk₀)⟩
  have hmul : (ρ k₀).toHom ≫ (ρ k'.1).toHom = (ρ k.1).toHom := by
    rw [← AutOver.toHom_mul, ← map_mul, inv_mul_cancel_right]
  have hsub : Set.range ((piece ρ K U W k).ι ≫ restrictHom ρ K W hW hk₀) ⊆
      Set.range (piece ρ K U W k').ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (ρ k'.1).toHom.base (W.ι (((piece ρ K U W k).ι ≫ restrictHom ρ K W hW hk₀) z)) ∈
      (U : Set M)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, restrictHom_ι_assoc,
      hmul]
    exact Ambient.mem_U_of_ι (piece ρ K U W k) z
  let j := IsOpenImmersion.lift (piece ρ K U W k').ι
    ((piece ρ K U W k).ι ≫ restrictHom ρ K W hW hk₀) hsub
  have hj : j ≫ (piece ρ K U W k').ι = (piece ρ K U W k).ι ≫ restrictHom ρ K W hW hk₀ :=
    IsOpenImmersion.lift_fac _ _ _
  have hjU : j ≫ toU ρ K U W k' = toU ρ K U W k := by
    rw [← cancel_mono U.ι, Category.assoc, toU_ι, ← Category.assoc, hj, Category.assoc,
      restrictHom_ι_assoc, hmul, toU_ι]
  rw [← Category.assoc, ← hj, Category.assoc, piece_ι_extend, ← Category.assoc, hjU,
    piece_ι_extend]

include hL hcover in
/-- **The induced quotient inside `W`.** -/
theorem isQuotient_iU_p (hLK : L ≤ K) {Q : Scheme.{u}} {π : M ⟶ Q}
    (hπ : IsFiniteLevelQuotient ρ K π) :
    IsFiniteLevelQuotient (restrictAction ρ L U hLU) ⊤
      (iU U W hUW ≫ p ρ K W hWc hW hπ) where
  invariant γ _ := by
    rw [← cancel_mono (V ρ K W hWc hW hπ).ι, Category.assoc, Category.assoc, p_ι,
      reassoc_of% (iU_ι U W hUW), ← Category.assoc, restrictAction_ι, Category.assoc,
      hπ.invariant γ.1 (hLK γ.2)]
  universal T g hg := by
    have hg' : ∀ (l : Γ) (hl : l ∈ L), restrictHom ρ L U hLU hl ≫ g = g :=
      fun l hl => hg ⟨l, hl⟩ trivial
    have hq := isQuotient_p ρ K W hWc hW hπ
    have hinv : ∀ γ ∈ (⊤ : Subgroup K), (restrictAction ρ K W hW γ).toHom ≫
        extend ρ K L U W hLU hL hcover g hg' = extend ρ K L U W hLU hL hcover g hg' :=
      fun γ _ => extend_invariant ρ K L U W hLU hL hcover hW g hg' γ.1 γ.2
    refine ⟨hq.desc _ hinv, ?_, ?_⟩
    · show (iU U W hUW ≫ p ρ K W hWc hW hπ) ≫ _ = g
      rw [Category.assoc, IsFiniteLevelQuotient.proj_desc]
      exact iU_extend ρ K L U W hLU hL hcover hUW g hg'
    · intro h hh
      beta_reduce at hh
      apply hq.hom_ext
      rw [IsFiniteLevelQuotient.proj_desc]
      apply hom_ext_of_pieces ρ K U W hcover
      intro k
      rw [piece_ι_extend]
      have hpk := hq.invariant ⟨k.1, k.2⟩ trivial
      change restrictHom ρ K W hW k.2 ≫ p ρ K W hWc hW hπ = p ρ K W hWc hW hπ at hpk
      rw [← hpk, ← Category.assoc, ← Category.assoc, piece_ι_restrictHom ρ K U W hW hUW,
        Category.assoc, Category.assoc, ← Category.assoc (iU U W hUW), hh]

end VasiuICM.FiniteLevel.InducedQuotient
