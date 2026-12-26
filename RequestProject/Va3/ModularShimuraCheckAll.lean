import RequestProject.Va3.ModularShimuraCheck
import RequestProject.Va3.FiniteTransitionsAffine

/-!
# Non-vacuity of Va3 6.2.3, direction 1, on the GL2 tower at every level

The modular full model and all its levels are affine and of finite type over `ℤ_(p)`, so all its
transitions are finite (`isFinite_transition_of_isAffine`), every level is regular
(`levelRegular_of_finite`), and `inducedFullModel_of_shimura_finite` applies to `ϕ = id`, `U = ⊤`
with the generic-fibre data at every compact open `K₁`, also above `H₀`.
-/

noncomputable section

namespace VasiuICM

open AlgebraicGeometry CategoryTheory ICMGeometry FiniteLevel FiniteLevel.InducedQuotient
open ICMGeometry.FullPrimeToPSourceConclusion FiniteLevel.ClopenQuotient
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance modularShimuraAllTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

local instance modularShimuraAllTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

local instance modularShimuraAllDVR : IsDiscreteValuationRing ((basePrime p hp).localRing) :=
  StandardModularIntegralComponentBase.modularBasePrime_discreteValuationRing p hp

local instance modularShimuraAllTotallyDisconnected : TotallyDisconnectedSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) := by
  haveI := totallyDisconnectedSpace_rationalAwayFromPAdeleRing p hp
  exact totallyDisconnectedSpace_of_continuous_injective
    (AffineGroupHopf.Points.coordinateFunction_continuous _ _) DFunLike.coe_injective

local notation "Cmod" => modularSelfConclusion p hp hp5

instance modular_isAffine_model : IsAffine (Cmod).model :=
  inferInstanceAs (IsAffine (Spec _))

instance modular_isAffine_level (K : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) :
    IsAffine ((Cmod).levels K).Q :=
  awayOriginalFullCompactOpenQuotient_isAffine p hp hp5 K

/-- **All transitions of the modular tower are finite.** -/
theorem modular_isFinite_transition ⦃H H' : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))⦄
    (h : H.toSubgroup ≤ H'.toSubgroup) : IsFinite ((Cmod).levels.transition h) :=
  isFinite_transition_of_isAffine (Cmod)
    (fun K => (awayOriginalFullCompactOpenQuotient_geometry p hp hp5 K).2.2.2.1) h

/-- **Every level of the modular tower is regular**, also above `H₀`. -/
theorem modular_levelRegular (K : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) :
    LevelRegular (Cmod) K :=
  levelRegular_of_finite (Cmod) (modular_isFinite_transition p hp hp5) K

set_option maxHeartbeats 1600000 in
/-- **The generic-fibre data for `ϕ = id`, `U = ⊤` on the GL2 tower at every level.** -/
def modularShimuraGenericDataAll (K : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (π : Γ(baseScheme ((basePrime p hp).localRing), ⊤)) :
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
      (modular_levelRegular p hp hp5 K).finite (continuous_id.comp continuous_subtypeVal)
      (isGood_id (Cmod).action ⊤ (fun _ _ _ _ => trivial) K.toSubgroup) P hP b hb
  hX := 𝟙 _
  j := 𝟙 _
  hcomm := by simp
  hσ := fun k => by simp
  hrange := fun x _ => ⟨x, rfl⟩
  hη := fun x _ => ⟨x, rfl⟩

/-- **Non-vacuity of `inducedFullModel_of_shimura_finite` on the GL2 tower**: with `ϕ = id`,
`U = ⊤` and a uniformiser `π` of `ℤ_(p)`, the generic-fibre data exist at every level `K₁`, and
the theorem gives a full model, with every hypothesis proved. -/
def modularInducedFullModelOfShimura (π : Γ(baseScheme ((basePrime p hp).localRing), ⊤))
    (hπ : IsRegular π) :
    FullPrimeToPSourceConclusion
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing)) :=
  inducedFullModel_of_shimura_finite (Cmod) (modular_isFinite_transition p hp hp5)
    (MonoidHom.id _) ⊤ isClosed_univ (fun _ _ _ _ => trivial) (Cmod).baseLevel
    (by intro x hx; simpa using hx) π hπ
    (fun K₁ => ⟨K₁, by rw [Subgroup.map_id], ⟨modularShimuraGenericDataAll p hp hp5 K₁ π⟩⟩)
    continuous_id (fun K₂ => K₂.isCompact) (fun K₂ hK₂ => by simpa using hK₂)
    (fun fY hfY => denseRange_genericFibreProj_of_smooth fY hfY)
    (by
      have : Surjective (Cmod).structureMorphism := modularFullStructure_surjective p hp hp5
      have : Surjective (⊤ : (Cmod).model.Opens).ι := ⟨fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
      infer_instance)

end VasiuICM
