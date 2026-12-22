import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# Hecke translations between actual finite levels

Source: Va3, §§3.2.3(1)-(2), 3.3.2 and the proof of Lemma 6.2.3.
The group action belongs to the all-level model. On finite quotients, a
translation changes the level by conjugation; at a fixed level the resulting
object is a two-legged correspondence, not a full-group action.

The source was reread from `Va3_src/Va3_2003.tex`, Git blob
`caea0e1cde70a2cd7615aa00740bce342995d380`. The constructions here are the
formal quotient-theoretic consequences of those source clauses.

This module uses the existing `HeckeAction` convention
`(rho (g * h)).toHom = (rho h).toHom ≫ (rho g).toHom`.
Accordingly translation by `rho g` sends a level `K` to `g K g⁻¹`.
The pointwise right-translation convention on adelic double quotients uses
the inverse parameter and hence the conjugate `g⁻¹ K g`; no equality between
the two conventions is silently assumed.

The common source `K ∩ g⁻¹ K g` gives actual finite-etale surjective maps
on both legs whenever `K` lies in the smooth tower. Smoothness, finite
presentation and EP of the all-level model are not used.
-/

noncomputable section
namespace VasiuICM.FiniteLevel
open AlgebraicGeometry CategoryTheory
universe u v

namespace CompactOpenSubgroup
variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- Conjugating a compact open level preserves its actual topological
conditions. The convention matches translation by `ρ g` on schemes. -/
def heckeConjugate (K : CompactOpenSubgroup Γ) (g : Γ) : CompactOpenSubgroup Γ where
  toSubgroup := K.toSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom
  isCompact' := by
    have hset : ((K.toSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom : Subgroup Γ) : Set Γ) =
        (fun k => g * k * g⁻¹) '' (K : Set Γ) := by
      ext x
      constructor
      · intro hx
        refine ⟨g⁻¹ * x * g, ?_, ?_⟩
        · change g⁻¹ * x * (g⁻¹)⁻¹ ∈ K at hx
          simpa only [inv_inv] using! hx
        · simp [mul_assoc]
      · rintro ⟨k, hk, rfl⟩
        change g⁻¹ * (g * k * g⁻¹) * (g⁻¹)⁻¹ ∈ K
        simpa [mul_assoc] using! hk
    change IsCompact (((K.toSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom : Subgroup Γ) : Set Γ))
    rw [hset]
    exact K.isCompact.image (IsTopologicalGroup.continuous_conj g)
  isOpen' := K.isOpen.preimage (IsTopologicalGroup.continuous_conj g⁻¹)

@[simp]
theorem mem_heckeConjugate (K : CompactOpenSubgroup Γ) (g x : Γ) :
    x ∈ K.heckeConjugate g ↔ g⁻¹ * x * g ∈ K := by
  change g⁻¹ * x * (g⁻¹)⁻¹ ∈ K ↔ _
  rw [inv_inv]

theorem heckeConjugate_mono {K L : CompactOpenSubgroup Γ}
    (h : K.toSubgroup ≤ L.toSubgroup) (g : Γ) :
    (K.heckeConjugate g).toSubgroup ≤ (L.heckeConjugate g).toSubgroup :=
  Subgroup.comap_mono h
end CompactOpenSubgroup

namespace IsFiniteLevelQuotient
variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  {ρ : HeckeAction Γ f} {K L N : Subgroup Γ}
  {Q R T : Scheme.{u}} {π : M ⟶ Q} {π' : M ⟶ R} {π'' : M ⟶ T}

/-- Translation by an actual all-level action element descends whenever its
conjugate of the source level is contained in the target level. -/
theorem heckeTranslate_invariant (h' : IsFiniteLevelQuotient ρ L π')
    (g : Γ) (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ L) :
    ∀ k ∈ K, (ρ k).toHom ≫ (ρ g).toHom ≫ π' = (ρ g).toHom ≫ π' := by
  intro k hk
  have hk' : g * k = (g * k * g⁻¹) * g := by simp [mul_assoc]
  calc
    _ = (ρ (g * k)).toHom ≫ π' := by simp
    _ = (ρ ((g * k * g⁻¹) * g)).toHom ≫ π' :=
      congrArg (fun z => (ρ z).toHom ≫ π') hk'
    _ = (ρ g).toHom ≫ π' := by
      rw [map_mul, AutOver.toHom_mul, Category.assoc, h'.invariant _ (hg k hk)]

def heckeTranslate (h : IsFiniteLevelQuotient ρ K π)
    (h' : IsFiniteLevelQuotient ρ L π') (g : Γ)
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ L) : Q ⟶ R :=
  h.desc ((ρ g).toHom ≫ π') (h'.heckeTranslate_invariant g hg)

@[reassoc (attr := simp)]
theorem proj_heckeTranslate (h : IsFiniteLevelQuotient ρ K π)
    (h' : IsFiniteLevelQuotient ρ L π') (g : Γ)
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ L) :
    π ≫ h.heckeTranslate h' g hg = (ρ g).toHom ≫ π' :=
  h.proj_desc _ _

@[reassoc (attr := simp)]
theorem heckeTranslate_over (h : IsFiniteLevelQuotient ρ K π)
    (h' : IsFiniteLevelQuotient ρ L π') (g : Γ)
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ L) :
    h.heckeTranslate h' g hg ≫ h'.structMor = h.structMor := by
  apply h.hom_ext
  rw [proj_heckeTranslate_assoc, proj_structMor,
    AutOver.toHom_over, proj_structMor]

/-- Composition of Hecke maps uses multiplication in the actual action
convention. This law holds between different quotient schemes. -/
theorem heckeTranslate_comp (h : IsFiniteLevelQuotient ρ K π)
    (h' : IsFiniteLevelQuotient ρ L π') (h'' : IsFiniteLevelQuotient ρ N π'')
    (g g' : Γ) (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ L)
    (hg' : ∀ k ∈ L, g' * k * g'⁻¹ ∈ N) :
    h.heckeTranslate h' g hg ≫ h'.heckeTranslate h'' g' hg' =
      h.heckeTranslate h'' (g' * g) (by
        intro k hk
        simpa [mul_assoc] using! hg' (g * k * g⁻¹) (hg k hk)) := by
  apply h.hom_ext
  rw [proj_heckeTranslate_assoc, proj_heckeTranslate,
    proj_heckeTranslate]
  simp

/-- Translation identifies quotients at conjugate levels; inverse translation
is constructed and verified, rather than postulated as an isomorphism. -/
def heckeTranslateIso (h : IsFiniteLevelQuotient ρ K π)
    (h' : IsFiniteLevelQuotient ρ L π') (g : Γ)
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ L)
    (hgi : ∀ k ∈ L, g⁻¹ * k * g ∈ K) : Q ≅ R where
  hom := h.heckeTranslate h' g hg
  inv := h'.heckeTranslate h g⁻¹ (by simpa using! hgi)
  hom_inv_id := by
    apply h.hom_ext
    simp only [proj_heckeTranslate_assoc, proj_heckeTranslate]
    rw [← Category.assoc]
    simp
  inv_hom_id := by
    apply h'.hom_ext
    simp only [proj_heckeTranslate_assoc, proj_heckeTranslate]
    rw [← Category.assoc]
    simp

end IsFiniteLevelQuotient
namespace FiniteLevelSystem
variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{u}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)

/-- The all-level action induces an actual isomorphism between conjugate
finite levels. It does not define a full-group action at a fixed finite level. -/
def heckeTranslateIso (K : CompactOpenSubgroup Γ) (g : Γ) :
    (D K).Q ≅ (D (K.heckeConjugate g)).Q :=
  (D K).isQuotient.heckeTranslateIso (D (K.heckeConjugate g)).isQuotient g
    (by
      intro k hk
      change g * k * g⁻¹ ∈ K.heckeConjugate g
      simpa [mul_assoc] using! hk)
    (by
      intro k hk
      exact (CompactOpenSubgroup.mem_heckeConjugate K g k).mp hk)

@[reassoc (attr := simp)]
theorem proj_heckeTranslateIso (K : CompactOpenSubgroup Γ) (g : Γ) :
    (D K).proj ≫ (D.heckeTranslateIso K g).hom =
      (ρ g).toHom ≫ (D (K.heckeConjugate g)).proj := by
  simp only [heckeTranslateIso, IsFiniteLevelQuotient.heckeTranslateIso,
    IsFiniteLevelQuotient.proj_heckeTranslate]

@[reassoc (attr := simp)]
theorem heckeTranslateIso_over (K : CompactOpenSubgroup Γ) (g : Γ) :
    (D.heckeTranslateIso K g).hom ≫ (D (K.heckeConjugate g)).structMor =
      (D K).structMor := by
  apply (D K).isQuotient.hom_ext
  rw [proj_heckeTranslateIso_assoc, FiniteLevelQuotient.proj_structMor,
    AutOver.toHom_over, FiniteLevelQuotient.proj_structMor]

/-- Hecke translation is compatible with the actual degeneracy morphisms
between levels. -/
theorem heckeTranslateIso_natural {K L : CompactOpenSubgroup Γ}
    (h : K.toSubgroup ≤ L.toSubgroup) (g : Γ) :
    D.transition h ≫ (D.heckeTranslateIso L g).hom =
      (D.heckeTranslateIso K g).hom ≫
        D.transition (CompactOpenSubgroup.heckeConjugate_mono h g) := by
  apply (D K).isQuotient.hom_ext
  simp only [proj_transition_assoc, proj_heckeTranslateIso,
    proj_heckeTranslateIso_assoc, proj_transition]

/-- The common source level of the genuine two-legged Hecke correspondence. -/
def heckeSourceLevel (K : CompactOpenSubgroup Γ) (g : Γ) : CompactOpenSubgroup Γ :=
  K.inf (K.heckeConjugate g⁻¹)

theorem heckeSourceLevel_le (K : CompactOpenSubgroup Γ) (g : Γ) :
    (heckeSourceLevel K g).toSubgroup ≤ K.toSubgroup :=
  CompactOpenSubgroup.inf_le_left _ _

theorem heckeSourceLevel_conjugate_le (K : CompactOpenSubgroup Γ) (g : Γ) :
    ((heckeSourceLevel K g).heckeConjugate g).toSubgroup ≤ K.toSubgroup := by
  intro k hk
  have hi := (CompactOpenSubgroup.mem_heckeConjugate (heckeSourceLevel K g) g k).mp hk
  have hi' := (CompactOpenSubgroup.mem_heckeConjugate K g⁻¹ (g⁻¹ * k * g)).mp hi.2
  simpa [mul_assoc] using! hi'

/-- First leg of the Hecke correspondence at `K`: the usual degeneracy map. -/
def heckeLeft (K : CompactOpenSubgroup Γ) (g : Γ) :
    (D (heckeSourceLevel K g)).Q ⟶ (D K).Q :=
  D.transition (heckeSourceLevel_le K g)

/-- Second leg: translate upstairs, descend to the conjugate level, then
pass to `K`. No endomorphism of `M/K` by arbitrary `g` is assumed. -/
def heckeRight (K : CompactOpenSubgroup Γ) (g : Γ) :
    (D (heckeSourceLevel K g)).Q ⟶ (D K).Q :=
  (D.heckeTranslateIso (heckeSourceLevel K g) g).hom ≫
    D.transition (heckeSourceLevel_conjugate_le K g)

@[reassoc (attr := simp)]
theorem proj_heckeLeft (K : CompactOpenSubgroup Γ) (g : Γ) :
    (D (heckeSourceLevel K g)).proj ≫ D.heckeLeft K g = (D K).proj := by
  exact D.proj_transition _

@[reassoc (attr := simp)]
theorem proj_heckeRight (K : CompactOpenSubgroup Γ) (g : Γ) :
    (D (heckeSourceLevel K g)).proj ≫ D.heckeRight K g =
      (ρ g).toHom ≫ (D K).proj := by
  simp [heckeRight]

/-- Both actual legs are finite étale as soon as the target level is within
the smooth finite-level tower. Smoothness of the all-level scheme is unused. -/
theorem heckeCorrespondence_finite_etale {H₀ : CompactOpenSubgroup Γ}
    (hD : IsSmoothLevelTower D H₀) (K : CompactOpenSubgroup Γ)
    (hK : K.toSubgroup ≤ H₀.toSubgroup) (g : Γ) :
    IsFinite (D.heckeLeft K g) ∧ Etale (D.heckeLeft K g) ∧
      IsFinite (D.heckeRight K g) ∧ Etale (D.heckeRight K g) := by
  refine ⟨hD.finite (heckeSourceLevel_le K g) hK,
    hD.etale (heckeSourceLevel_le K g) hK, ?_, ?_⟩
  · haveI := hD.finite (heckeSourceLevel_conjugate_le K g) hK
    unfold heckeRight
    infer_instance
  · haveI := hD.etale (heckeSourceLevel_conjugate_le K g) hK
    unfold heckeRight
    infer_instance

@[reassoc (attr := simp)]
theorem heckeLeft_over (K : CompactOpenSubgroup Γ) (g : Γ) :
    D.heckeLeft K g ≫ (D K).structMor = (D (heckeSourceLevel K g)).structMor := by
  exact D.transition_structMor _

@[reassoc (attr := simp)]
theorem heckeRight_over (K : CompactOpenSubgroup Γ) (g : Γ) :
    D.heckeRight K g ≫ (D K).structMor = (D (heckeSourceLevel K g)).structMor := by
  simp [heckeRight]

/-- The two finite-etale legs are covers: surjectivity is inherited from
the source-supported level transitions and the proved translation isomorphism. -/
theorem heckeCorrespondence_surjective {H₀ : CompactOpenSubgroup Γ}
    (hD : IsSmoothLevelTower D H₀) (K : CompactOpenSubgroup Γ)
    (hK : K.toSubgroup ≤ H₀.toSubgroup) (g : Γ) :
    Surjective (D.heckeLeft K g) ∧ Surjective (D.heckeRight K g) := by
  refine ⟨hD.surjective (heckeSourceLevel_le K g) hK, ?_⟩
  haveI := hD.surjective (heckeSourceLevel_conjugate_le K g) hK
  unfold heckeRight
  infer_instance

end FiniteLevelSystem
end VasiuICM.FiniteLevel

#print axioms VasiuICM.FiniteLevel.IsFiniteLevelQuotient.heckeTranslateIso
#print axioms VasiuICM.FiniteLevel.FiniteLevelSystem.heckeTranslateIso_natural
#print axioms VasiuICM.FiniteLevel.FiniteLevelSystem.heckeCorrespondence_finite_etale

#print axioms VasiuICM.FiniteLevel.FiniteLevelSystem.heckeCorrespondence_surjective
