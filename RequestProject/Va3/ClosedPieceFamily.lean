import RequestProject.Va3.ClopenInterAction
import RequestProject.Conditional.FiniteLevelHeckeTranslations

/-!
# The family of open and closed pieces cut out by a stable set of points (Va3 6.2.3, direction 1)

`D` a finite-level system of a scheme `M` with a Hecke action `ρ` of `Γ`, `ϕ : Γ₁ →* Γ`, and `R` a set of
points of `M` stable under `ϕ(Γ₁)` (the image of `Sh(G₁,X₁)/H_{1,p}`). For a level `K`, `Vset K` is the
closure of the image of `R` in `M/K`, and `Wset K` its preimage in `M`.

* `Wset_mono`: `K' ≤ K` gives `Wset K' ⊆ Wset K`;
* `Wset_translate`: `ρ (ϕ γ)` maps `Wset K` into `Wset L` when `ϕ γ · K · (ϕ γ)⁻¹ ⊆ L`.

Restricted to the levels at which `Vset K` is open (and closed), these are the members of the family
cutting out the closed piece `𝓜 = ⋂ π_K⁻¹(V_K)` (`Va3/ClopenInterSubscheme.lean`): directed and stable
as soon as such levels are cofinal (`admissible_*`).
-/

noncomputable section

namespace VasiuICM.Va3.ClosedPiece

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

universe u v w

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type w} [Group Γ₁] {S M : Scheme.{u}} {f : M ⟶ S}
  {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ) (R : Set M)

/-- The closure of the image of `R` in `M/K`. -/
def Vset (K : CompactOpenSubgroup Γ) : Set (D K).Q := closure ((D K).proj.base '' R)

theorem isClosed_Vset (K : CompactOpenSubgroup Γ) : IsClosed (Vset D R K) := isClosed_closure

/-- Its preimage in `M`. -/
def Wset (K : CompactOpenSubgroup Γ) : Set M := (D K).proj.base ⁻¹' Vset D R K

theorem isClosed_Wset (K : CompactOpenSubgroup Γ) : IsClosed (Wset D R K) :=
  (isClosed_Vset D R K).preimage (D K).proj.base.hom.continuous

theorem subset_Wset (K : CompactOpenSubgroup Γ) : R ⊆ Wset D R K :=
  fun x hx => subset_closure ⟨x, hx, rfl⟩

theorem Wset_mono {K K' : CompactOpenSubgroup Γ} (h : K'.toSubgroup ≤ K.toSubgroup) :
    Wset D R K' ⊆ Wset D R K := by
  intro x hx
  have ht : (D K).proj.base x = (D.transition h).base ((D K').proj.base x) := by
    rw [← Scheme.Hom.comp_apply, D.proj_transition]
  show (D K).proj.base x ∈ closure ((D K).proj.base '' R)
  rw [ht]
  have hcont := (D.transition h).base.hom.continuous
  refine image_closure_subset_closure_image hcont ⟨_, hx, rfl⟩ |> fun h' => ?_
  have himg : (D.transition h).base '' ((D K').proj.base '' R) = (D K).proj.base '' R := by
    rw [Set.image_image]
    refine Set.image_congr fun y _ => ?_
    rw [← Scheme.Hom.comp_apply, D.proj_transition]
  rwa [himg] at h'

theorem Wset_translate (ϕ : Γ₁ →* Γ) (hR : ∀ γ : Γ₁, ∀ x ∈ R, (ρ (ϕ γ)).toHom.base x ∈ R)
    (γ : Γ₁) {K L : CompactOpenSubgroup Γ} (hKL : ∀ k ∈ K, ϕ γ * k * (ϕ γ)⁻¹ ∈ L) :
    ∀ x ∈ Wset D R K, (ρ (ϕ γ)).toHom.base x ∈ Wset D R L := by
  intro x hx
  set h := (D K).isQuotient.heckeTranslate (D L).isQuotient (ϕ γ) hKL
  have hfac : ∀ y, (D L).proj.base ((ρ (ϕ γ)).toHom.base y) = h.base ((D K).proj.base y) := by
    intro y
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      IsFiniteLevelQuotient.proj_heckeTranslate]
  show (D L).proj.base ((ρ (ϕ γ)).toHom.base x) ∈ closure ((D L).proj.base '' R)
  rw [hfac]
  have h' := image_closure_subset_closure_image h.base.hom.continuous ⟨_, hx, rfl⟩
  refine closure_mono ?_ h'
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨_, hR γ y hy, hfac y⟩

/-- The levels at which the closure of the image of `R` is open. -/
def Admissible (K : CompactOpenSubgroup Γ) : Prop := IsOpen (Vset D R K)

/-- The member of the family at an admissible level. -/
def W (K : {K : CompactOpenSubgroup Γ // Admissible D R K}) : M.Opens :=
  ⟨Wset D R K.1, K.2.preimage (D K.1).proj.base.hom.continuous⟩

theorem isClosed_W (K : {K : CompactOpenSubgroup Γ // Admissible D R K}) :
    IsClosed ((W D R K : M.Opens) : Set M) := isClosed_Wset D R K.1

/-- With admissible levels cofinal, the family is directed downwards. -/
theorem directed_W (hcof : ∀ K : CompactOpenSubgroup Γ, ∃ K' : CompactOpenSubgroup Γ,
    K'.toSubgroup ≤ K.toSubgroup ∧ Admissible D R K') :
    Directed (· ≥ ·) (W D R) := by
  intro K K'
  obtain ⟨K'', hle, hK''⟩ := hcof (K.1.inf K'.1)
  exact ⟨⟨K'', hK''⟩, Wset_mono D R (hle.trans (CompactOpenSubgroup.inf_le_left K.1 K'.1)),
    Wset_mono D R (hle.trans (CompactOpenSubgroup.inf_le_right K.1 K'.1))⟩

/-- With admissible levels cofinal, the family is stable under `ϕ(Γ₁)`. -/
theorem stable_W (ϕ : Γ₁ →* Γ) (hR : ∀ γ : Γ₁, ∀ x ∈ R, (ρ (ϕ γ)).toHom.base x ∈ R)
    (hcof : ∀ K : CompactOpenSubgroup Γ, ∃ K' : CompactOpenSubgroup Γ,
      K'.toSubgroup ≤ K.toSubgroup ∧ Admissible D R K') :
    ∀ γ : Γ₁, ∀ i, ∃ j, ∀ x ∈ ((W D R j : M.Opens) : Set M),
      (ρ (ϕ γ)).toHom.base x ∈ ((W D R i : M.Opens) : Set M) := by
  intro γ i
  obtain ⟨K', hle, hK'⟩ := hcof (i.1.heckeConjugate (ϕ γ)⁻¹)
  refine ⟨⟨K', hK'⟩, Wset_translate D R ϕ hR γ fun k hk => ?_⟩
  have := (CompactOpenSubgroup.mem_heckeConjugate i.1 (ϕ γ)⁻¹ k).1 (hle hk)
  simpa [mul_assoc] using this

end VasiuICM.Va3.ClosedPiece
