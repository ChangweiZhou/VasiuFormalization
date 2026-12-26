import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Transfer of invariance (step (3c) of the route to `IsGood`, Va3 3.2.15 / 6.2.3)

Let `σ i : X ⟶ X` (`i : ι`) be endomorphisms of a scheme over `q : X ⟶ Y`
(`σ i ≫ q = q`), with `q` affine and universally closed, and let `P` single out some of the
indices (in the application: `σ i` for `i ∈ L`, the stabiliser of `U`, and `P i` for
`i ∈ φ(K₁)`). Assume

* (fibres) the fibres of `q` are `σ`-orbits;
* (points) every `σ i` moves each point to where some `σ j` with `P j` moves it;
* (sections) on the preimage of every affine open of `Y`, a section fixed by all `σ j` with `P j`
  is fixed by all `σ i`.

Then every morphism `g : X ⟶ T` invariant under the `σ j` with `P j` is invariant under all `σ i`.
This is the gluing step: the target `T` is arbitrary.
-/

noncomputable section

namespace VasiuICM.InvarianceTransfer

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable {X Y : Scheme.{u}} {ι : Type*} (σ : ι → (X ⟶ X)) (P : ι → Prop) (q : X ⟶ Y)
  (hq : ∀ i, σ i ≫ q = q)

include hq in
theorem preimage_le (i : ι) (W : Y.Opens) : q ⁻¹ᵁ W ≤ σ i ⁻¹ᵁ (q ⁻¹ᵁ W) := by
  intro x hx
  change q ((σ i) x) ∈ W
  have : q ((σ i) x) = (σ i ≫ q) x := rfl
  rw [this, hq i]
  exact hx

/-- The endomorphism of the sections over `q⁻¹ W` given by `σ i`. -/
def secMap (i : ι) (W : Y.Opens) : Γ(X, q ⁻¹ᵁ W) ⟶ Γ(X, q ⁻¹ᵁ W) :=
  (σ i).appLE (q ⁻¹ᵁ W) (q ⁻¹ᵁ W) (preimage_le σ q hq i W)

variable [IsAffineHom q] [UniversallyClosed q]
  (hfib : ∀ x y : X, q x = q y → ∃ i, (σ i) x = y)
  (hpts : ∀ i (x : X), ∃ j, P j ∧ (σ i) x = (σ j) x)
  (hsec : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
    (∀ j, P j → secMap σ q hq j W b = b) → ∀ i, secMap σ q hq i W b = b)

include hfib hpts in
/-- Every point has a neighbourhood `q⁻¹ W`, `W` affine, inside `g⁻¹ V` for some affine `V`. -/
theorem exists_nbhd {T : Scheme.{u}} (g : X ⟶ T) (hg : ∀ j, P j → σ j ≫ g = g) (x : X) :
    ∃ (W : Y.Opens) (V : T.Opens), IsAffineOpen W ∧ IsAffineOpen V ∧ x ∈ q ⁻¹ᵁ W ∧
      q ⁻¹ᵁ W ≤ g ⁻¹ᵁ V := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
  let O : X.Opens := g ⁻¹ᵁ V
  have hgσ : ∀ i (y : X), g ((σ i) y) = g y := by
    intro i y
    obtain ⟨j, hj, hy⟩ := hpts i y
    rw [hy]
    change (σ j ≫ g) y = g y
    rw [hg j hj]
  have hO : ∀ i, ∀ y ∈ (O : Set X), (σ i) y ∈ (O : Set X) := by
    intro i y hy
    change g ((σ i) y) ∈ V
    rw [hgσ]; exact hy
  -- `q` of the complement of `O` is closed and misses `q x`
  let C : Set Y := q '' (O : Set X)ᶜ
  have hC : IsClosed C := q.isClosedMap _ O.isOpen.isClosed_compl
  have hxO : x ∈ (O : Set X) := hxV
  have hqx : q x ∉ C := by
    rintro ⟨c, hc, hcx⟩
    obtain ⟨i, hi⟩ := hfib x c hcx.symm
    exact hc (hi ▸ hO i x hxO)
  obtain ⟨_, ⟨W, hW, rfl⟩, hqxW, hWC⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hqx hC.isOpen_compl
  refine ⟨W, V, hW, hV, hqxW, ?_⟩
  intro y hy
  by_contra hyO
  exact hWC hy ⟨y, hyO, rfl⟩

include hsec in
/-- On `q⁻¹ W` with `W` affine and `q⁻¹ W ≤ g⁻¹ V`, `V` affine, `σ i ≫ g` and `g` agree. -/
theorem restrict_eq {T : Scheme.{u}} (g : X ⟶ T) (hg : ∀ j, P j → σ j ≫ g = g) (i : ι)
    (W : Y.Opens) (V : T.Opens) (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (hWV : q ⁻¹ᵁ W ≤ g ⁻¹ᵁ V) :
    (q ⁻¹ᵁ W).ι ≫ σ i ≫ g = (q ⁻¹ᵁ W).ι ≫ g := by
  have hWV' : ∀ k, q ⁻¹ᵁ W ≤ (σ k ≫ g) ⁻¹ᵁ V := fun k =>
    (preimage_le σ q hq k W).trans (fun y hy => hWV hy)
  have happ : ∀ k, (σ k ≫ g).appLE V (q ⁻¹ᵁ W) (hWV' k) =
      g.appLE V (q ⁻¹ᵁ W) hWV ≫ secMap σ q hq k W := by
    intro k
    rw [secMap, Scheme.Hom.appLE_comp_appLE]
  have key : (σ i ≫ g).appLE V (q ⁻¹ᵁ W) (hWV' i) = g.appLE V (q ⁻¹ᵁ W) hWV := by
    rw [happ]
    ext t
    have hfix : ∀ j, P j → secMap σ q hq j W (g.appLE V (q ⁻¹ᵁ W) hWV t) =
        g.appLE V (q ⁻¹ᵁ W) hWV t := by
      intro j hj
      have h1 := happ j
      have h2 : (σ j ≫ g).appLE V (q ⁻¹ᵁ W) (hWV' j) = g.appLE V (q ⁻¹ᵁ W) hWV := by
        congr 1; exact hg j hj
      rw [h2] at h1
      exact (congrArg (fun φ => φ t) h1).symm
    exact hsec W hW _ hfix i
  have : IsAffine (q ⁻¹ᵁ W) := IsAffineHom.isAffine_preimage W hW
  have : IsAffine V := hV
  have hres : (σ i ≫ g).resLE V (q ⁻¹ᵁ W) (hWV' i) = g.resLE V (q ⁻¹ᵁ W) hWV := by
    apply ext_of_isAffine
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top, key]
  have e1 := Scheme.Hom.resLE_comp_ι (σ i ≫ g) (hWV' i)
  have e2 := Scheme.Hom.resLE_comp_ι g hWV
  rw [← e1, ← e2, hres]

include hfib hpts hsec in
/-- **Transfer of invariance.** -/
theorem comp_eq_of_forall {T : Scheme.{u}} (g : X ⟶ T) (hg : ∀ j, P j → σ j ≫ g = g) (i : ι) :
    σ i ≫ g = g := by
  choose W V hW hV hxW hWV using exists_nbhd σ P q hfib hpts g hg
  have hcov : IsOpenCover (fun x : X => q ⁻¹ᵁ W x) := by
    apply IsOpenCover.mk
    rw [eq_top_iff]
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨x, hxW x⟩
  refine (X.openCoverOfIsOpenCover _ hcov).hom_ext _ _ (fun x => ?_)
  exact restrict_eq σ P q hq hsec g hg i (W x) (V x) (hW x) (hV x) (hWV x)

/-! ## The sections hypothesis from torsion-freeness and the generic statement

If the sections over `q⁻¹ W` have no `π`-torsion and every section fixed by the `σ j` with `P j`
becomes, after multiplication by a power of `π`, a section pulled back from `W` (the generic
statement, in ring form), then it is fixed by every `σ i`: each `σ i` fixes pulled-back sections
because `σ i ≫ q = q`. No normality is needed for this step.
-/

theorem secMap_app (i : ι) (W : Y.Opens) (a : Γ(Y, W)) :
    secMap σ q hq i W (q.app W a) = q.app W a := by
  have h : q.app W ≫ secMap σ q hq i W = q.app W := by
    rw [secMap, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    congr 1
    · exact hq i
  exact congrArg (fun φ => φ a) h

theorem fixed_of_generic (W : Y.Opens) (πW : Γ(Y, W))
    (htors : ∀ (n : ℕ) (b : Γ(X, q ⁻¹ᵁ W)), q.app W πW ^ n * b = 0 → b = 0)
    (b : Γ(X, q ⁻¹ᵁ W)) (m : ℕ) (a : Γ(Y, W)) (hab : q.app W πW ^ m * b = q.app W a) (i : ι) :
    secMap σ q hq i W b = b := by
  have h := congrArg (secMap σ q hq i W) hab
  rw [map_mul, map_pow, secMap_app, secMap_app, ← hab] at h
  apply sub_eq_zero.1
  exact htors m _ (by rw [mul_sub, h, sub_self])

end VasiuICM.InvarianceTransfer
