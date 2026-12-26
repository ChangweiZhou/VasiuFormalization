import RequestProject.Va3.InvariantQuotientScheme
import RequestProject.Va3.FiniteOrbits
import RequestProject.Va3.SectionContinuity
import RequestProject.Va3.LevelProjIntegral

/-!
# Invariant sections at a level of a tower (input (L6'') from the tower)

Let `M` be the limit of a system of level quotients `M/K` (a `FiniteLevelSystem` with
`IsLimitOfAllLevels`) whose transitions are finite. Then for every compact open `K` and affine open
`P` of `M/K`, a section of `M` over the preimage of `P` that is fixed by `K` comes from `P`. This is
(L6'') of Va3 6.2.3 for the generic Shimura tower of `G₁`, so (L6'') becomes a consequence of
`Sh(G₁) = lim Sh_K(G₁)` with finite transitions.
-/

noncomputable section

namespace VasiuICM.TowerInvariants

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.InvarianceTransfer

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)

/-- The action of a level on the limit. -/
def σT (K : CompactOpenSubgroup Γ) (k : K.toSubgroup) : M ⟶ M := (ρ k.1).toHom

theorem σT_one (K : CompactOpenSubgroup Γ) : σT (ρ := ρ) K 1 = 𝟙 _ := by simp [σT]

theorem σT_mul (K : CompactOpenSubgroup Γ) (a b : K.toSubgroup) :
    σT (ρ := ρ) K (a * b) = σT (ρ := ρ) K b ≫ σT (ρ := ρ) K a := by simp [σT]

theorem proj_invariantT (K : CompactOpenSubgroup Γ) (k : K.toSubgroup) :
    σT (ρ := ρ) K k ≫ (D K).proj = (D K).proj :=
  (D K).isQuotient.invariant k.1 k.2

/-- **Open stabilisers** of sections over preimages of affine opens of a level, for a limit with
affine transitions. -/
theorem isOpen_stab (hlim : IsLimitOfAllLevels D)
    (hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (D.transition h)) (K : CompactOpenSubgroup Γ) (W : (D K).Q.Opens)
    (hW : IsAffineOpen W) (b : Γ(M, (D K).proj ⁻¹ᵁ W)) :
    IsOpen {k : K.toSubgroup | secMap (σT K) (D K).proj (proj_invariantT D K) k W b = b} := by
  haveI : ∀ {i j : LevelsBelow K} (h : i ⟶ j),
      IsAffineHom ((belowLevelDiagram D K).map h) := fun {i j} h =>
    hA (H := i.1) (H' := j.1) (leOfHom h)
  let B : M.Opens := (D K).proj ⁻¹ᵁ W
  obtain ⟨j, hji, hfix⟩ := exists_level_fixing_section (D := D) (H₀ := K) hlim ⟨K, le_rfl⟩ W hW
    (B.topIso.inv b)
  have hfixB : ∀ k (hk : k ∈ j.1.toSubgroup) (e : B ≤ (ρ k).toHom ⁻¹ᵁ B),
      (ρ k).toHom.appLE B B e b = b := by
    intro k hk e
    have h1 := hfix k hk
    dsimp only [Scheme.Hom.appTop] at h1
    rw [Scheme.Hom.resLE_app_top] at h1
    simp only [CommRingCat.comp_apply] at h1
    rw [← CommRingCat.comp_apply B.topIso.inv B.topIso.hom, Iso.inv_hom_id,
      CommRingCat.id_apply] at h1
    exact (ConcreteCategory.bijective_of_isIso B.topIso.inv).1 h1
  let N : Subgroup K.toSubgroup := j.1.toSubgroup.subgroupOf K.toSubgroup
  have hN : IsOpen (N : Set K.toSubgroup) := j.1.isOpen.preimage continuous_subtype_val
  have hNS : N ≤ SectionContinuity.stab (σT K) (D K).proj (proj_invariantT D K) (σT_one K)
      (σT_mul K) W b := fun k hk => hfixB k.1 hk _
  exact Subgroup.isOpen_mono hNS hN

/-- **Invariant sections come from the level** (the tower form of (L6'')): for a limit with finite
transitions, a section over the preimage of an affine open `P` of `M/K` that is fixed by `K`
comes from `P`. -/
theorem exists_app_of_invariant (hlim : IsLimitOfAllLevels D)
    (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (D.transition h)) (K : CompactOpenSubgroup Γ) (P : (D K).Q.Opens)
    (hP : IsAffineOpen P) (b : Γ(M, (D K).proj ⁻¹ᵁ P))
    (hb : ∀ k, secMap (σT K) (D K).proj (proj_invariantT D K) k P b = b) :
    ∃ a, (D K).proj.app P a = b := by
  haveI : IsIntegralHom (D K).proj := isIntegralHom_proj_of_finite hlim hfin K
  have hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (D.transition h) := fun _ _ h => have := hfin h; inferInstance
  haveI : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isCompact'
  exact InvariantQuotientScheme.exists_app_of_isQuotient (D K).proj (σT K) (proj_invariantT D K)
    (fun U hU c => FiberOrbit.finite_range_secMap _ _ (proj_invariantT D K) (σT_one K) (σT_mul K)
      U c (isOpen_stab D hlim hA K U hU c))
    (fun g hg => (D K).isQuotient.universal g (fun γ hγ => hg ⟨γ, hγ⟩)) P hP b hb

end VasiuICM.TowerInvariants
