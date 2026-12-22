/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New field identity-fibre frame, constructed from the accepted local smooth
rank-one basis producer selected from anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicIdentityDifferentialComparison

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u
noncomputable section

namespace AnthropicIdentityDifferentialFrame

/-- Pull back an actual global section, with an explicit restriction to the
top open to avoid any chosen equality transport on section modules. -/
def pullbackGlobalSection {X Y : Scheme.{u}} (φ : X ⟶ Y) {L : Y.Modules}
    (s : Γ(L, ⊤)) : Γ((Scheme.Modules.pullback φ).obj L, ⊤) :=
  ((Scheme.Modules.pullback φ).obj L).presheaf.map
    (homOfLE (show (⊤ : X.Opens) ≤ φ ⁻¹ᵁ ⊤ by intro x hx; trivial)).op
    (Scheme.Modules.pullbackLocalSection φ s)

theorem isFrameOn_pullbackGlobalSection {X Y : Scheme.{u}} (φ : X ⟶ Y)
    {L : Y.Modules} {s : Γ(L, ⊤)} (hs : Scheme.Modules.IsFrameOn s ⊤) :
    Scheme.Modules.IsFrameOn (pullbackGlobalSection φ s) ⊤ := by
  have h := (hs.pullbackLocalSection φ).map
    (homOfLE (show (⊤ : X.Opens) ≤ φ ⁻¹ᵁ ⊤ by intro x hx; trivial))
  intro W hW _
  exact h hW (by intro x hx; trivial)

end AnthropicIdentityDifferentialFrame

namespace GoodReductionJacobian.RelativeGroupLaw

open AnthropicIdentityDifferentialFrame

variable {K : Type u} [Field K]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of K)}
  (LG : RelativeGroupLaw K g) [SmoothOfRelativeDimension 1 g]

/-- A genuine local smooth Kähler basis near the identity, pulled back to
Spec K, supplies a global frame of the actual identity-fibre sheaf. The
field hypothesis is used exactly when its spectrum has only one point. -/
theorem exists_identityDifferentialFrame :
    ∃ ξ : Γ(LG.identityDifferentials, ⊤), Scheme.Modules.IsFrameOn ξ ⊤ := by
  classical
  let x₀ : Spec (CommRingCat.of K) := default
  obtain ⟨U, hxU, e, he⟩ :=
    g.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension 1
      (LG.identitySection.base x₀)
  have hs : Scheme.Modules.IsFrameOn (e 0) U :=
    Scheme.Modules.isFrameOn_of_forall_exists_basis_one g.kaehler e he
  have htop : LG.identitySection ⁻¹ᵁ U = ⊤ := by
    apply top_le_iff.mp
    intro x hx
    change LG.identitySection.base x ∈ U
    have hxx : x = x₀ := Subsingleton.elim _ _
    simpa only [hxx] using! hxU
  let i := homOfLE (show (⊤ : (Spec (CommRingCat.of K)).Opens) ≤
      LG.identitySection ⁻¹ᵁ U by rw [htop])
  refine ⟨LG.identityDifferentials.presheaf.map i.op
    (Scheme.Modules.pullbackLocalSection LG.identitySection (e 0)), ?_⟩
  have h := (hs.pullbackLocalSection LG.identitySection).map i
  intro W hW _
  exact h hW (by rw [htop]; exact le_top)

/-- Choose from the proved existence result; no basis or frame is assumed. -/
def identityDifferentialFrame : Γ(LG.identityDifferentials, ⊤) :=
  Classical.choose LG.exists_identityDifferentialFrame

theorem identityDifferentialFrame_isFrame :
    Scheme.Modules.IsFrameOn LG.identityDifferentialFrame ⊤ :=
  Classical.choose_spec LG.exists_identityDifferentialFrame

variable {B : Type u} [CommRing B] [Algebra K B]
  (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K B))) g)

/-- The identity frame transported through the constructed local comparison
gives an actual frame on every affine parameter pullback of the original
Kähler sheaf. Compatibility and descent of these sections remain separate. -/
def identityChartDifferentialFrame :
    Γ((Scheme.Modules.pullback a.1).obj g.kaehler, ⊤) :=
  (LG.identityDifferentialComparisonIso a).inv.app ⊤
    (pullbackGlobalSection (Spec.map (CommRingCat.ofHom (algebraMap K B)))
      LG.identityDifferentialFrame)

theorem identityChartDifferentialFrame_isFrame :
    Scheme.Modules.IsFrameOn (LG.identityChartDifferentialFrame a) ⊤ := by
  exact (isFrameOn_pullbackGlobalSection
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    LG.identityDifferentialFrame_isFrame).map_iso
      (LG.identityDifferentialComparisonIso a).symm

end GoodReductionJacobian.RelativeGroupLaw

end
