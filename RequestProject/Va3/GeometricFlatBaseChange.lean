import RequestProject.Va3.GeometricBasis
import RequestProject.Va3.GeometricLevelQuotient
import RequestProject.Foundations.QuotientPushout
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Geometric level quotients are stable under flat base change

For a pullback square `X' → X`, `X' → Y'`, `X → Y`, `Y' → Y` with `Y' → Y` flat and `q : X → Y` affine, a
compact group acting on `X` over `Y` and on `X'` over `Y'` compatibly. If the section conditions of a
geometric quotient (injective `q.app`, open stabilisers, invariant sections pulled back) hold over every
affine open of `Y`, they hold over every affine open of `Y'` (`affine_case`, `conditions_baseChange`).
OPEN-10: the level quotients of a full model commute with the base change `O_(v₂) → O_(v₁)`.
-/

noncomputable section

namespace VasiuICM.GeometricFlatBaseChange

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite VasiuICM.InvarianceTransfer

universe u

section SecMap

variable {X Y : Scheme.{u}} {G : Type*} [Group G] (τ : G → (X ⟶ X)) (q : X ⟶ Y) (hq : ∀ k, τ k ≫ q = q)

theorem secMap_one (hτ1 : τ 1 = 𝟙 X) (W : Y.Opens) : secMap τ q hq 1 W = 𝟙 _ := by
  have key : ∀ (f : X ⟶ X) (_ : f = 𝟙 X) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ U), f.appLE U U e = 𝟙 _ := by
    rintro _ rfl U e
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
    exact X.presheaf.map_id _
  exact key _ hτ1 _ _

theorem secMap_app' (i : G) (W : Y.Opens) (a : Γ(Y, W)) :
    secMap τ q hq i W (q.app W a) = q.app W a := by
  have h : q.app W ≫ secMap τ q hq i W = q.app W := by
    rw [secMap, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    congr 1
    · exact hq i
  exact congrArg (fun φ => φ a) h

theorem secMap_mul (hτm : ∀ a b, τ (a * b) = τ b ≫ τ a) (a b : G) (W : Y.Opens) :
    secMap τ q hq (a * b) W = secMap τ q hq a W ≫ secMap τ q hq b W := by
  simp only [secMap, hτm, Scheme.Hom.appLE_comp_appLE]

end SecMap

section Square

variable {X Y X' Y' : Scheme.{u}} {q : X ⟶ Y} {q' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
  (hP : IsPullback g' q' q g)

include hP in
theorem preimage_le (W : Y.Opens) (V : Y'.Opens) (hVW : V ≤ g ⁻¹ᵁ W) :
    q' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ (q ⁻¹ᵁ W) := by
  intro x hx
  change (g' ≫ q) x ∈ W
  rw [hP.w]
  exact hVW hx

include hP in
/-- **The ring square over affine opens is a pushout.** -/
theorem isPushout_appLE [IsAffineHom q] [IsAffineHom q'] (W : Y.Opens) (hW : IsAffineOpen W)
    (V : Y'.Opens) (hV : IsAffineOpen V) (hVW : V ≤ g ⁻¹ᵁ W) :
    IsPushout (g.appLE W V hVW) (q.app W) (q'.app V) (g'.appLE (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) (preimage_le hP W V hVW)) := by
  have hUY : q' ⁻¹ᵁ V = g' ⁻¹ᵁ (q ⁻¹ᵁ W) ⊓ q' ⁻¹ᵁ V := (inf_eq_right.2 (preimage_le hP W V hVW)).symm
  have hpb := Scheme.Hom.isPullback_resLE hP hVW (le_refl (q ⁻¹ᵁ W)) hUY
  haveI : IsAffine W.toScheme := hW
  haveI : IsAffine V.toScheme := hV
  haveI : IsAffine (q ⁻¹ᵁ W).toScheme := hW.preimage q
  have hpo := (isPushout_appTop_of_isPullback hpb).flip
  rw [Scheme.Hom.app_eq_appLE q, Scheme.Hom.app_eq_appLE q']
  refine hpo.of_iso W.topIso V.topIso (q ⁻¹ᵁ W).topIso (q' ⁻¹ᵁ V).topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso g W V hVW).hom.w.symm
  · exact (arrowResLEAppIso q W (q ⁻¹ᵁ W) le_rfl).hom.w.symm
  · exact (arrowResLEAppIso q' V (q' ⁻¹ᵁ V) le_rfl).hom.w.symm
  · exact (arrowResLEAppIso g' (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) _).hom.w.symm

variable [IsAffineHom q] [IsAffineHom q'] [Flat g]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (τ : G → (X ⟶ X)) (τ' : G → (X' ⟶ X')) (hq : ∀ k, τ k ≫ q = q) (hq' : ∀ k, τ' k ≫ q' = q')
  (hτ1 : τ 1 = 𝟙 X) (hτm : ∀ a b, τ (a * b) = τ b ≫ τ a)
  (hτ1' : τ' 1 = 𝟙 X') (hτm' : ∀ a b, τ' (a * b) = τ' b ≫ τ' a)
  (hgτ : ∀ k, τ' k ≫ g' = g' ≫ τ k)

omit [IsAffineHom q] [IsAffineHom q'] [Flat g] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
include hgτ in
theorem secMap_comm (k : G) (W : Y.Opens) (V : Y'.Opens) (hVW : V ≤ g ⁻¹ᵁ W) :
    g'.appLE (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) (preimage_le hP W V hVW) ≫ secMap τ' q' hq' k V =
      secMap τ q hq k W ≫ g'.appLE (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) (preimage_le hP W V hVW) := by
  simp only [secMap, Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (f₁ f₂ : X' ⟶ X) (_ : f₁ = f₂) (U : X.Opens) (U' : X'.Opens) (e₁ e₂),
      f₁.appLE U U' e₁ = f₂.appLE U U' e₂ := by rintro _ _ rfl U U' e₁ e₂; rfl
  exact key _ _ (hgτ k) _ _ _ _

include hP hτ1 hτm hτ1' hτm' hgτ in
/-- **The section conditions pass from an affine open `W` of `Y` to an affine open `V ⊆ g⁻¹ W` of `Y'`.** -/
theorem affine_case (W : Y.Opens) (hW : IsAffineOpen W) (V : Y'.Opens) (hV : IsAffineOpen V)
    (hVW : V ≤ g ⁻¹ᵁ W) (hinj : Function.Injective (q.app W))
    (hcont : ∀ b, IsOpen {k | secMap τ q hq k W b = b})
    (hinv : ∀ b, (∀ k, secMap τ q hq k W b = b) → ∃ a, q.app W a = b) :
    Function.Injective (q'.app V) ∧ (∀ b', IsOpen {k | secMap τ' q' hq' k V b' = b'}) ∧
      (∀ b', (∀ k, secMap τ' q' hq' k V b' = b') → ∃ a', q'.app V a' = b') := by
  have hle := preimage_le hP W V hVW
  letI : Algebra Γ(Y, W) Γ(Y', V) := (g.appLE W V hVW).hom.toAlgebra
  letI : Algebra Γ(Y, W) Γ(X, q ⁻¹ᵁ W) := (q.app W).hom.toAlgebra
  letI : Algebra Γ(Y', V) Γ(X', q' ⁻¹ᵁ V) := (q'.app V).hom.toAlgebra
  letI : Algebra Γ(X, q ⁻¹ᵁ W) Γ(X', q' ⁻¹ᵁ V) := (g'.appLE _ _ hle).hom.toAlgebra
  letI : Algebra Γ(Y, W) Γ(X', q' ⁻¹ᵁ V) := (g.appLE W V hVW ≫ q'.app V).hom.toAlgebra
  have hpo := isPushout_appLE hP W hW V hV hVW
  haveI : IsScalarTower Γ(Y, W) Γ(Y', V) Γ(X', q' ⁻¹ᵁ V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Γ(Y, W) Γ(X, q ⁻¹ᵁ W) Γ(X', q' ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_eq fun a => ConcreteCategory.congr_hom hpo.w a
  haveI : Algebra.IsPushout Γ(Y, W) Γ(Y', V) Γ(X, q ⁻¹ᵁ W) Γ(X', q' ⁻¹ᵁ V) :=
    CommRingCat.isPushout_iff_isPushout.1 hpo
  haveI : Module.Flat Γ(Y, W) Γ(Y', V) := HasRingHomProperty.appLE @Flat g ‹Flat g› ⟨W, hW⟩ ⟨V, hV⟩ hVW
  let σ : G →* (Γ(X, q ⁻¹ᵁ W) →ₐ[Γ(Y, W)] Γ(X, q ⁻¹ᵁ W)) :=
    { toFun := fun k => { (secMap τ q hq k⁻¹ W).hom with commutes' := fun a => secMap_app' τ q hq k⁻¹ W a }
      map_one' := by
        ext b
        simp [secMap_one τ q hq hτ1]
      map_mul' := fun a b => by
        ext x
        simp [mul_inv_rev, secMap_mul τ q hq hτm] }
  let σ' : G →* (Γ(X', q' ⁻¹ᵁ V) →ₐ[Γ(Y', V)] Γ(X', q' ⁻¹ᵁ V)) :=
    { toFun := fun k => { (secMap τ' q' hq' k⁻¹ V).hom with
        commutes' := fun a => secMap_app' τ' q' hq' k⁻¹ V a }
      map_one' := by
        ext b
        simp [secMap_one τ' q' hq' hτ1']
      map_mul' := fun a b => by
        ext x
        simp [mul_inv_rev, secMap_mul τ' q' hq' hτm'] }
  have hcomp : ∀ k b, σ' k (algebraMap Γ(X, q ⁻¹ᵁ W) Γ(X', q' ⁻¹ᵁ V) b) =
      algebraMap Γ(X, q ⁻¹ᵁ W) Γ(X', q' ⁻¹ᵁ V) (σ k b) := fun k b =>
    ConcreteCategory.congr_hom (secMap_comm hP τ τ' hq hq' hgτ k⁻¹ W V hVW) b
  have hstab : ∀ b, IsOpen {h | σ h b = b} := fun b =>
    (hcont b).preimage continuous_inv
  refine ⟨VasiuICM.Foundations.QuotientPushout.injective hinj, fun b' => ?_, fun b' hb' => ?_⟩
  · have := VasiuICM.Foundations.QuotientPushout.isOpen_stab σ σ' hcomp hstab b'
    have h2 := this.preimage continuous_inv
    convert h2 using 1
    ext k
    simp [σ']
  · exact VasiuICM.Foundations.QuotientPushout.exists_of_invariant σ σ' hcomp hstab
      (fun b hb => hinv b fun k => by simpa [σ] using hb k⁻¹) b' fun h => by simpa [σ'] using hb' h⁻¹

include hP hτ1 hτm hτ1' hτm' hgτ in
/-- **The section conditions of a geometric quotient pass to the flat base change**, over every affine
open of `Y'`. -/
theorem conditions_baseChange
    (hinj : ∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W))
    (hcont : ∀ W : Y.Opens, IsAffineOpen W → ∀ b, IsOpen {k | secMap τ q hq k W b = b})
    (hinv : ∀ W : Y.Opens, IsAffineOpen W → ∀ b, (∀ k, secMap τ q hq k W b = b) → ∃ a, q.app W a = b) :
    (∀ V : Y'.Opens, IsAffineOpen V → Function.Injective (q'.app V)) ∧
      (∀ V : Y'.Opens, IsAffineOpen V → ∀ b', IsOpen {k | secMap τ' q' hq' k V b' = b'}) ∧
      (∀ V : Y'.Opens, IsAffineOpen V → ∀ b', (∀ k, secMap τ' q' hq' k V b' = b') →
        ∃ a', q'.app V a' = b') := by
  let 𝔅 : Set Y'.Opens := {V | IsAffineOpen V ∧ ∃ W : Y.Opens, IsAffineOpen W ∧ V ≤ g ⁻¹ᵁ W}
  have h𝔅 : ∀ (U : Y'.Opens) (y : Y'), y ∈ U → ∃ V ∈ 𝔅, y ∈ V ∧ V ≤ U := by
    intro U y hy
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      Y'.isBasis_affineOpens.exists_subset_of_mem_open (a := y) (u := ((U ⊓ g ⁻¹ᵁ W : Y'.Opens) : Set Y'))
        ⟨hy, hyW⟩ (U ⊓ g ⁻¹ᵁ W).isOpen
    exact ⟨V, ⟨hV, W, hW, fun x hx => (hVU hx).2⟩, hyV, fun x hx => (hVU hx).1⟩
  have hb : ∀ V ∈ 𝔅, Function.Injective (q'.app V) ∧ (∀ b', IsOpen {k | secMap τ' q' hq' k V b' = b'}) ∧
      (∀ b', (∀ k, secMap τ' q' hq' k V b' = b') → ∃ a', q'.app V a' = b') := by
    rintro V ⟨hV, W, hW, hVW⟩
    exact affine_case hP τ τ' hq hq' hτ1 hτm hτ1' hτm' hgτ W hW V hV hVW (hinj W hW) (hcont W hW) (hinv W hW)
  have hinj' := VasiuICM.GeometricBasis.app_injective_of_basis q' 𝔅 h𝔅 fun V hV => (hb V hV).1
  refine ⟨fun V _ => hinj' V, fun V hV b' => ?_, fun V _ b' hb' => ?_⟩
  · exact VasiuICM.GeometricBasis.isOpen_stab_of_basis τ' q' hq' 𝔅 h𝔅 (fun V hV => (hb V hV).2.1) V
      hV.isCompact b'
  · exact VasiuICM.GeometricBasis.exists_app_of_basis τ' q' hq' 𝔅 h𝔅 (fun V hV => (hb V hV).1)
      (fun V hV => (hb V hV).2.2) V b' hb'

end Square

end VasiuICM.GeometricFlatBaseChange
