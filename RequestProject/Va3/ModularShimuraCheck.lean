import RequestProject.Va3.InducedModularCheck
import RequestProject.Va3.IsGoodFullPrimeToP
import RequestProject.Va3.IsGoodSections
import RequestProject.Vasiu.StandardModularPrimeArithmetic
import RequestProject.Foundations.AwayAdeleTopology

/-!
# Non-vacuity of the generic-fibre data for the GL2 tower (Va3 6.2.3, direction 1)

For the modular `GL₂(𝔸_f^p)` tower over `ℤ_(p)` (`p ≥ 5`) with `ϕ = id` and `U = ⊤`, at every level
`K ≤ H₀` the generic-fibre data `ShimuraGenericData` exist with `K₂ = K₁ = K` (`Tη = U`, `Z = V`,
`hX`, `j` identities), the level is regular (`levelRegular_of_le`), and so `isGood_of_shimura`
applies: all its hypotheses hold together. The quotient on sections comes from goodness of the
identity (`isGood_id`) through the scheme of invariants (`qU_exists_app_of_isGood`).
-/

noncomputable section

namespace VasiuICM

open AlgebraicGeometry CategoryTheory ICMGeometry FiniteLevel FiniteLevel.InducedQuotient
open ICMGeometry.FullPrimeToPSourceConclusion FiniteLevel.ClopenQuotient
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance modularShimuraCheckTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

local instance modularShimuraCheckTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

local instance modularShimuraCheckDVR : IsDiscreteValuationRing ((basePrime p hp).localRing) :=
  StandardModularIntegralComponentBase.modularBasePrime_discreteValuationRing p hp

/-- The points of `GL₂` over the away-from-`p` adeles are totally disconnected. -/
local instance modularShimuraCheckTotallyDisconnected : TotallyDisconnectedSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) := by
  haveI := totallyDisconnectedSpace_rationalAwayFromPAdeleRing p hp
  exact totallyDisconnectedSpace_of_continuous_injective
    (AffineGroupHopf.Points.coordinateFunction_continuous _ _) DFunLike.coe_injective

/-- The modular full model with its own generic fibre. -/
local notation "Cmod" => modularSelfConclusion p hp hp5

set_option maxHeartbeats 1600000 in
/-- **The generic-fibre data for `ϕ = id`, `U = ⊤` on the GL2 tower**, at a level `K ≤ H₀`. -/
def modularShimuraGenericData (K : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hK : K.toSubgroup ≤ (Cmod).baseLevel.toSubgroup) (π : Γ(baseScheme ((basePrime p hp).localRing), ⊤)) :
    ShimuraGenericData (Cmod) (MonoidHom.id _) ⊤ isClosed_univ (fun _ _ _ _ => trivial) K K π where
  Tη := ((⊤ : (Cmod).model.Opens) : Scheme)
  Z := (V (Cmod).action K.toSubgroup (translates (Cmod).action ⊤ K.toSubgroup)
    (isClosed_translates_model (Cmod) ⊤ isClosed_univ K)
    (translates_stable (Cmod).action ⊤ K.toSubgroup) ((Cmod).levels K).isQuotient : Scheme)
  σ' := GeometricLevelQuotient.τ (restrictActionVia (Cmod).action (MonoidHom.id _) ⊤
    (fun _ _ _ _ => trivial)) K.toSubgroup
  q' := qU (Cmod).action ⊤ K.toSubgroup (isClosed_translates_model (Cmod) ⊤ isClosed_univ K)
    ((Cmod).levels K).isQuotient
  hq' := fun k => qU_invariant (Cmod).action (MonoidHom.id _) ⊤ (fun _ _ _ _ => trivial)
    K.toSubgroup K.toSubgroup _ _ (by rw [Subgroup.map_id]) k.1 k.2
  hinv' := fun P hP b hb => by
    haveI : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isCompact'
    exact qU_exists_app_of_isGood (Cmod).levels (MonoidHom.id _) ⊤ (fun _ _ _ _ => trivial)
      K.toSubgroup K (by rw [Subgroup.map_id]) _ isClosed_univ (Cmod).isLimitOfLevels
      (levelRegular_of_le (Cmod) hK).finite (continuous_id.comp continuous_subtypeVal)
      (isGood_id (Cmod).action ⊤ (fun _ _ _ _ => trivial) K.toSubgroup) P hP b hb
  hX := 𝟙 _
  j := 𝟙 _
  hcomm := by simp
  hσ := fun k => by simp
  hrange := fun x _ => ⟨x, rfl⟩
  hη := fun x _ => ⟨x, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **All hypotheses of `isGood_of_shimura` hold together on the GL2 tower** (`ϕ = id`, `U = ⊤`,
`K ≤ H₀`, `π` any regular element of `ℤ_(p)`, e.g. `p`): the conclusion is goodness of `K` for `K`. -/
theorem modular_isGood_of_shimura (K : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hK : K.toSubgroup ≤ (Cmod).baseLevel.toSubgroup) (π : Γ(baseScheme ((basePrime p hp).localRing), ⊤))
    (hπ : IsRegular π) :
    IsGood (Cmod).action (MonoidHom.id _) ⊤ (fun _ _ _ _ => trivial) K.toSubgroup K.toSubgroup := by
  let d := modularShimuraGenericData p hp hp5 K hK π
  haveI := d.hX_open
  haveI := d.j_open
  exact isGood_of_shimura (Cmod) (MonoidHom.id _) continuous_id ⊤ isClosed_univ
    (fun _ _ _ _ => trivial) K K (levelRegular_of_le (Cmod) hK) (by rw [Subgroup.map_id]) π hπ
    d.σ' d.q' d.hq' d.hinv' d.hX d.j d.hcomm d.hσ d.hrange d.hη

/-- A uniformiser of `ℤ_(p)`, as a regular global section of `Spec ℤ_(p)`. -/
theorem exists_regular_uniformiser : ∃ π : Γ(baseScheme ((basePrime p hp).localRing), ⊤),
    IsRegular π ∧ ¬ IsUnit π := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ((basePrime p hp).localRing)
  let e := (Scheme.ΓSpecIso (CommRingCat.of ((basePrime p hp).localRing))).commRingCatIsoToRingEquiv
  have hc : e (e.symm ϖ) = ϖ := e.apply_symm_apply ϖ
  refine ⟨e.symm ϖ, ⟨fun a b h => e.injective ?_, fun a b h => e.injective ?_⟩, ?_⟩
  · have h' := congrArg e h
    erw [map_mul, map_mul, hc] at h'
    exact mul_left_cancel₀ hϖ.ne_zero h'
  · have h' := congrArg e h
    erw [map_mul, map_mul, hc] at h'
    exact mul_right_cancel₀ hϖ.ne_zero h'
  intro hu
  exact hϖ.not_isUnit (by convert hu.map e; exact (e.apply_symm_apply ϖ).symm)

/-- **Non-vacuity of `isGood_of_shimura` on the GL2 tower**, with a uniformiser of `ℤ_(p)`. -/
theorem modular_isGood_of_shimura_uniformiser (K : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hK : K.toSubgroup ≤ (Cmod).baseLevel.toSubgroup) :
    IsGood (Cmod).action (MonoidHom.id _) ⊤ (fun _ _ _ _ => trivial) K.toSubgroup K.toSubgroup := by
  obtain ⟨π, hπ, -⟩ := exists_regular_uniformiser p hp
  exact modular_isGood_of_shimura p hp hp5 K hK π hπ

end VasiuICM
