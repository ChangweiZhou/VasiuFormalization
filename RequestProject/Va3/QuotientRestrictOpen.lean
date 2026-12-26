import RequestProject.Va3.GeometricLevelQuotient
import RequestProject.Conditional.Va3InducedQuotientVia
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# A geometric level quotient restricted to the preimage of an open is a level quotient

Let `q : X ⟶ Y` be integral, `H`-invariant, surjective, with open stabilisers and invariant sections
pulled back over every affine open of `Y`, and `D ⊆ Y` open with `U = q⁻¹ D` stable under `Γ`. Then
`res : U ⟶ D` is a finite-level quotient of `U` by `H` (`isFiniteLevelQuotient_res`), given that `D` is
reduced. Sections over the preimage of an affine `W ⊆ D` are those of `X` over `q⁻¹(W)` (`r`), and the
action and `q` correspond (`r_secMap`, `r_app`).

Used for the generic fibre of the tower of a full model (the non-vacuity check of Va3 6.2.3, direction 1).
-/

noncomputable section

namespace VasiuICM.QuotientRestrict

open AlgebraicGeometry CategoryTheory VasiuICM.InvarianceTransfer VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.InducedQuotient

variable {Γ : Type} [Group Γ] {S X Y : Scheme.{0}} {f : X ⟶ S} (ρ : HeckeAction Γ f)
  (H : Subgroup Γ) (q : X ⟶ Y) (hqinv : ∀ γ ∈ H, (ρ γ).toHom ≫ q = q)
  (U : X.Opens) (D : Y.Opens) (hUD : q ⁻¹ᵁ D = U)
  (hU : ∀ γ ∈ (MonoidHom.id Γ).range, ∀ x ∈ (U : Set X), (ρ γ).toHom.base x ∈ (U : Set X))

/-- The restriction `U ⟶ D`. -/
def res : (U : Scheme) ⟶ (D : Scheme) :=
  IsOpenImmersion.lift D.ι (U.ι ≫ q) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx : U.ι.base x ∈ q ⁻¹ᵁ D := by rw [hUD]; exact x.2
    exact hx)

@[reassoc (attr := simp)] theorem res_ι : res q U D hUD ≫ D.ι = U.ι ≫ q :=
  IsOpenImmersion.lift_fac _ _ _

theorem res_eq : res q U D hUD = (X.isoOfEq hUD.symm).hom ≫ q ∣_ D := by
  rw [← cancel_mono D.ι, res_ι, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]

instance [IsIntegralHom q] : IsIntegralHom (res q U D hUD) := by
  rw [res_eq]; infer_instance

/-- The restricted action. -/
abbrev ρU : HeckeAction Γ (U.ι ≫ f) := restrictActionVia ρ (MonoidHom.id Γ) U hU

include hqinv in
theorem res_invariant : ∀ γ ∈ H, ((ρU ρ U hU) γ).toHom ≫ res q U D hUD = res q U D hUD := by
  intro γ hγ
  rw [← cancel_mono D.ι, Category.assoc, res_ι, restrictActionVia_ι_assoc, MonoidHom.id_apply,
    hqinv γ hγ]

theorem res_surjective (hs : Function.Surjective q) : Function.Surjective (res q U D hUD) := by
  intro d
  obtain ⟨x, hx⟩ := hs (D.ι.base d)
  have hxU : x ∈ U := by
    rw [← hUD]; show q.base x ∈ D; rw [hx]; exact d.2
  obtain ⟨u, rfl⟩ : x ∈ Set.range U.ι.base := by rw [Scheme.Opens.range_ι]; exact hxU
  refine ⟨u, D.ι.isOpenEmbedding.injective ?_⟩
  have e := congrArg (fun φ : (U : Scheme) ⟶ Y => φ.base u) (res_ι q U D hUD)
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
  rw [e]; exact hx

/-- The comparison of sections. -/
def r (W : (D : Scheme).Opens) :
    Γ(X, q ⁻¹ᵁ (D.ι ''ᵁ W)) ⟶ Γ((U : Scheme), res q U D hUD ⁻¹ᵁ W) :=
  U.ι.appLE (q ⁻¹ᵁ (D.ι ''ᵁ W)) (res q U D hUD ⁻¹ᵁ W) (by
    intro x hx
    show q.base (U.ι.base x) ∈ D.ι ''ᵁ W
    have e := congrArg (fun φ : (U : Scheme) ⟶ Y => φ.base x) (res_ι q U D hUD)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
    rw [← e]
    exact ⟨_, hx, rfl⟩)

theorem preimage_res (W : (D : Scheme).Opens) :
    res q U D hUD ⁻¹ᵁ W = U.ι ⁻¹ᵁ (q ⁻¹ᵁ (D.ι ''ᵁ W)) := by
  ext x
  have e := congrArg (fun φ : (U : Scheme) ⟶ Y => φ.base x) (res_ι q U D hUD)
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
  change (res q U D hUD).base x ∈ W ↔ q.base (U.ι.base x) ∈ D.ι ''ᵁ W
  rw [← e]
  constructor
  · intro h; exact ⟨_, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [D.ι.isOpenEmbedding.injective hyx] at hy

theorem r_bijective (W : (D : Scheme).Opens) : Function.Bijective (r q U D hUD W) := by
  have hle : q ⁻¹ᵁ (D.ι ''ᵁ W) ≤ U.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, ← hUD]
    intro x hx
    obtain ⟨y, -, hy⟩ := hx
    show q.base x ∈ D
    rw [← hy]; exact y.2
  have := U.ι.isIso_app _ hle
  have he : r q U D hUD W = U.ι.app _ ≫ (U : Scheme).presheaf.map (eqToHom (preimage_res q U D hUD W)).op := by
    rw [r, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  rw [he]
  exact ConcreteCategory.bijective_of_isIso _

include hqinv in
/-- The comparison of sections is equivariant. -/
theorem r_secMap (k : H) (W : (D : Scheme).Opens) (b : Γ(X, q ⁻¹ᵁ (D.ι ''ᵁ W))) :
    secMap (GeometricLevelQuotient.τ (ρU ρ U hU) H) (res q U D hUD)
        (fun k => res_invariant ρ H q hqinv U D hUD hU k.1 k.2) k W (r q U D hUD W b) =
      r q U D hUD W (secMap (GeometricLevelQuotient.τ ρ H) q (fun k => hqinv k.1 k.2) k (D.ι ''ᵁ W) b) := by
  simp only [secMap, r]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : Γ(X, q ⁻¹ᵁ (D.ι ''ᵁ W)) ⟶ Γ((U : Scheme), res q U D hUD ⁻¹ᵁ W) => φ b)
    (GeometricQuotient.appLE_congr' (by
      simp only [GeometricLevelQuotient.τ, ρU]
      rw [restrictActionVia_ι, MonoidHom.id_apply]) _ _ _ _)

/-- The comparison of sections is compatible with pulling back along `q` and `res`. -/
theorem r_app (W : (D : Scheme).Opens) (a : Γ(Y, D.ι ''ᵁ W)) :
    r q U D hUD W (q.app (D.ι ''ᵁ W) a) =
      (res q U D hUD).app W (D.ι.appLE (D.ι ''ᵁ W) W (by rw [Scheme.Hom.preimage_image_eq]) a) := by
  simp only [r]
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : Γ(Y, D.ι ''ᵁ W) ⟶ Γ((U : Scheme), res q U D hUD ⁻¹ᵁ W) => φ a)
    (GeometricQuotient.appLE_congr' (res_ι q U D hUD).symm _ _ _ _)

variable [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
  [IsIntegralHom q]

include hqinv in
/-- **The restriction of a geometric level quotient to the preimage of an open is a level quotient.** -/
theorem isFiniteLevelQuotient_res [IsReduced (D : Scheme)] (hs : Function.Surjective q)
    (hcont : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      IsOpen {k : H | secMap (GeometricLevelQuotient.τ ρ H) q (fun k => hqinv k.1 k.2) k W b = b})
    (hinv : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      (∀ k, secMap (GeometricLevelQuotient.τ ρ H) q (fun k => hqinv k.1 k.2) k W b = b) →
        ∃ a : Γ(Y, W), q.app W a = b) :
    IsFiniteLevelQuotient (ρU ρ U hU) H (res q U D hUD) := by
  have hsr := res_surjective q U D hUD hs
  refine GeometricLevelQuotient.isFiniteLevelQuotient (ρU ρ U hU) H (res q U D hUD)
    (res_invariant ρ H q hqinv U D hUD hU) hsr ?_ ?_ ?_
  · intro W _
    have : Surjective (res q U D hUD) := ⟨hsr⟩
    have : IsSchemeTheoreticallyDominant (res q U D hUD) := IsSchemeTheoreticallyDominant.of_isDominant _
    exact (res q U D hUD).app_injective W
  · intro W hW b
    obtain ⟨b₀, rfl⟩ := (r_bijective q U D hUD W).2 b
    have hW' : IsAffineOpen (D.ι ''ᵁ W) := hW.image_of_isOpenImmersion _
    convert hcont _ hW' b₀ using 1
    ext k
    simp only [Set.mem_setOf_eq]
    rw [r_secMap ρ H q hqinv U D hUD hU]
    exact (r_bijective q U D hUD W).1.eq_iff
  · intro W hW b hb
    obtain ⟨b₀, rfl⟩ := (r_bijective q U D hUD W).2 b
    have hW' : IsAffineOpen (D.ι ''ᵁ W) := hW.image_of_isOpenImmersion _
    obtain ⟨a₀, ha₀⟩ := hinv _ hW' b₀ (fun k => (r_bijective q U D hUD W).1 (by
      rw [← r_secMap ρ H q hqinv U D hUD hU]; exact hb k))
    exact ⟨_, (r_app q U D hUD W a₀).symm.trans (by rw [ha₀])⟩

end VasiuICM.QuotientRestrict
