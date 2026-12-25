import RequestProject.Vasiu.PeriodStageMobius
import RequestProject.Vasiu.PrincipalOriginalStagePeriodBijective
import RequestProject.Vasiu.ChartHolomorphic

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# The finite stages of the modular tower, with their holomorphic complex uniformization

For each level `N` (divisible by `3`, prime to `p`) the stage `Spec A_N` is a `ℚ`-scheme whose
complex points are the double cosets `GL₂(ℚ) \ (H^± × GL₂(𝔸_f)) / K(N)`
(`principalOriginalStagePeriodEquiv`). This uniformization is holomorphic in the sense of
`CanonicalShimuraModel.IsHolomorphicUniformization`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open StandardModularHodgePeriod GeneralLinearTwoAwayFromPCompactness PeriodSeries
open StandardModularFullLevelReduction CanonicalShimuraModel

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

/-- The stage of level `i` as a scheme over `ℚ`. -/
def stageRationalScheme (i : AwayRationalDrinfeldIndex p) : RationalScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom
    ((algebraMap (StandardModularIntegralLevelThree.CoordinateRing ℚ)
      (awayIndependentRationalStage p i).carrier).comp
      (algebraMap ℚ (StandardModularIntegralLevelThree.CoordinateRing ℚ)))))

/-- The complex uniformization of the stage of level `i`. -/
def stageUniformization (i : AwayRationalDrinfeldIndex p) :
    ComplexUniformization (generalLinearTwoFiniteAdelePrincipalLevel i.val)
      (stageRationalScheme p i) where
  equiv := (principalOriginalStagePeriodEquiv p hp h3p i).trans
    { toFun := fun x => ⟨x, spec_complex_to_rat_ext _ _⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem stageUniformization_shimuraPoint (i : AwayRationalDrinfeldIndex p) (J : HodgeDomain)
    (a : FiniteAdelicGL2) :
    ((stageUniformization p hp h3p i).equiv
      (shimuraPoint (generalLinearTwoFiniteAdelePrincipalLevel i.val) J a)).1 =
      fullAdelicOriginalStagePoint p hp h3p i J
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ a) := rfl

theorem awayPeriodOriginalStagePoint_eq_spec (i : AwayRationalDrinfeldIndex p) (J : HodgeDomain)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    awayPeriodOriginalStagePoint p hp h3p J k i =
      Spec.map (CommRingCat.ofHom (stageValue p hp h3p i J k)) := by
  unfold stageValue
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

theorem hodgePointOfCoordinate_eq_periodPoint {τ : ℂ} (h : τ.im ≠ 0) :
    hodgePointOfCoordinate ⟨τ, h⟩ = periodPoint (-τ) := by
  have h' : (-τ).im ≠ 0 := by simpa using h
  rw [periodPoint, dif_pos h']
  congr 1
  exact Subtype.ext (neg_neg τ).symm

/-- **The uniformization of each stage is holomorphic.** -/
theorem stageUniformization_isHolomorphic (i : AwayRationalDrinfeldIndex p) :
    IsHolomorphicUniformization (stageUniformization p hp h3p i) := by
  intro a A ι _
  let g := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ a
  let q := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g, rationalAdelicLatticeIntegralFactor_integral g⟩
  let Q := ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹
  let k' := fullIntegralAwayMatrixRestriction p hp k
  have hpt : ∀ J : HodgeDomain,
      ((stageUniformization p hp h3p i).equiv
        (shimuraPoint (generalLinearTwoFiniteAdelePrincipalLevel i.val) J a)).1 =
        Spec.map (CommRingCat.ofHom (stageValue p hp h3p i (rationalConjugateHodgePoint Q J) k')) := by
    intro J
    rw [stageUniformization_shimuraPoint,
      fullAdelicOriginalStagePoint_of_factorization p hp h3p i J g q k
        (rationalAdelicLatticeLeftFactor_factorization g),
      awayPeriodOriginalStagePoint_eq_spec]
  let ψ : ℂ → (CommRingCat.of (awayIndependentRationalStage p i).carrier ⟶ CommRingCat.of ℂ) := fun τ =>
    CommRingCat.ofHom (stageValue p hp h3p i (rationalConjugateHodgePoint Q (periodPoint (-τ))) k')
  have hψ : ∀ f, DifferentiableOn ℂ (fun τ => (ψ τ).hom f) nonreal := by
    intro f
    have hneg : Set.MapsTo (fun τ : ℂ => -τ) nonreal nonreal := fun τ hτ => by
      have h' : τ.im ≠ 0 := hτ
      change (-τ).im ≠ 0
      rw [Complex.neg_im, neg_ne_zero]; exact h'
    exact ((stageValue_rationalConjugate_differentiableOn p hp h3p i Q k' f).comp
      differentiable_neg.differentiableOn hneg).congr fun τ _ => rfl
  obtain ⟨hD, hF⟩ := ChartHolomorphic.chart_holomorphic nonreal ψ ι isOpen_nonreal hψ
  have hψpt : ∀ τ (h : τ.im ≠ 0), Spec.map (ψ τ) =
      ((stageUniformization p hp h3p i).equiv
        (shimuraPoint (generalLinearTwoFiniteAdelePrincipalLevel i.val)
          (hodgePointOfCoordinate ⟨τ, h⟩) a)).1 := by
    intro τ h
    rw [hpt, hodgePointOfCoordinate_eq_periodPoint h]
  have hDeq : {τ : ℂ | ∃ h : τ.im ≠ 0, ∃ φ : A ⟶ CommRingCat.of ℂ,
      Spec.map φ ≫ ι = ((stageUniformization p hp h3p i).equiv
        (shimuraPoint (generalLinearTwoFiniteAdelePrincipalLevel i.val)
          (hodgePointOfCoordinate ⟨τ, h⟩) a)).1} =
      {τ | τ ∈ nonreal ∧ ∃ φ : A ⟶ CommRingCat.of ℂ, Spec.map φ ≫ ι = Spec.map (ψ τ)} := by
    ext τ
    constructor
    · rintro ⟨h, φ, hφ⟩; exact ⟨h, φ, hφ.trans (hψpt τ h).symm⟩
    · rintro ⟨h, φ, hφ⟩; exact ⟨h, φ, hφ.trans (hψpt τ h)⟩
  dsimp only
  rw [hDeq]
  refine ⟨hD, fun f => ?_⟩
  obtain ⟨F, hFd, hFe⟩ := hF f
  refine ⟨F, hFd, fun τ h φ hφ => hFe τ h φ (hφ.trans (hψpt τ h).symm)⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.stageUniformization_isHolomorphic
