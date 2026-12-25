import RequestProject.Vasiu.StageHeckeFactorization
import RequestProject.Vasiu.StageMatrixKernelGeneral
import RequestProject.Vasiu.FullAdelicOriginalAwayNormalFormEquivariance
import RequestProject.Vasiu.AwayPrincipalLevelFiniteKernelResidue
import RequestProject.Vasiu.AwayIntegralMatrixLevelEquiv
import RequestProject.Vasiu.AwayIntegralMatrixResidueKernel
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionSurjective

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Hecke maps between finite stages, for matrices away from `p`

For an away-from-`p` adelic matrix `h` that conjugates the principal level `K^p(N)` into
`K^p(N')`, the map `A(h) ≫ proj_{N'}` from the rational moduli limit descends along
`proj_N` to a morphism of finite stages. It realizes right translation by the full lift of
`h⁻¹` on complex points.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularPeriodUniformization
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
open ModularCurveShimura

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- The full away action on the rational limit (contravariant). -/
abbrev fullMap (h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    awayIndependentRationalLimitScheme p ⟶ awayIndependentRationalLimitScheme p :=
  awayIndependentRationalFullMatrixMap p hp h

include hp5 in
theorem fullMap_integral (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    fullMap p hp k.val = awayIndependentRationalIntegralLimitMap p hp (awayIntegralMatrixToLevel p hp k) := by
  have h := congrArg (fun a : Aut (Over.mk (awayIndependentRationalGenericStructure p hp hp5)) =>
    a.asIso.hom.left) (awayIndependentRationalFullRepresentedAction_integral p hp hp5
      (awayIntegralMatrixToLevel p hp k))
  have he : GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (awayIntegralMatrixToLevel p hp k).val = k.val :=
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).apply_symm_apply _
  change (awayIndependentRationalFullMatrixAction p hp hp5
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (awayIntegralMatrixToLevel p hp k).val)).asIso.hom.left = _ at h
  rw [he, awayIndependentRationalFullMatrixAction_hom] at h
  exact h

theorem integralLimitMap_projection (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalIntegralLimitMap p hp (awayIntegralMatrixToLevel p hp k) ≫
      awayIndependentRationalLimitProjection p i =
    awayIndependentRationalLimitProjection p i ≫
      originalStageMatrixMap ℚ (awayIndependentRationalStage p i) i.three_dvd
        (awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k⁻¹) := by
  have hr : awayIndependentRationalIntegralResidue p hp i (awayIntegralMatrixToLevel p hp k)⁻¹ =
      awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k⁻¹ := by
    change awayIntegralMatrixResidue p hp i.val _ i.coprime
      (awayIntegralLevelMatrixHom p hp (awayIntegralMatrixToLevel p hp k)⁻¹) = _
    rw [map_inv, awayIntegralMatrixToLevel_matrix]
  rw [awayIndependentRationalIntegralLimitMap_projection]
  unfold awayIndependentRationalIntegralStageMap
  rw [hr]

include hp5 in
/-- Projections are invariant under the principal level. -/
theorem fullMap_principal_projection
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (i : AwayRationalDrinfeldIndex p)
    (hk : awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k = 1) :
    fullMap p hp k.val ≫ awayIndependentRationalLimitProjection p i =
      awayIndependentRationalLimitProjection p i := by
  rw [fullMap_integral p hp hp5, integralLimitMap_projection, map_inv, hk, inv_one,
    originalStageMatrixMap_one]
  exact Category.comp_id _

/-- The transitions of the rational tower are epimorphisms. -/
theorem awayIndependentRationalTransition_epi {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    Epi (awayIndependentRationalTransition p h) := by
  have hfe := originalPrescribedDrinfeldTransitionMap_finiteEtale ℚ
    (show i.toRational.val ≤ j.toRational.val from h) i.three_dvd
    (awayIndependentRationalStage p i) (awayIndependentRationalStage p j)
  have : Etale (awayIndependentRationalTransition p h) := hfe.2
  have : Surjective (awayIndependentRationalTransition p h) :=
    originalPrescribedDrinfeldTransitionMap_surjective ℚ _ _ _ _
  exact Flat.epi_of_flat_of_surjective _

/-- `h` conjugates the principal level `K^p(N)` into `K^p(N')`. -/
def AwayHeckeCondition (N N' : AwayRationalDrinfeldIndex p)
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) : Prop :=
  ∀ k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp),
    awayIntegralMatrixResidue p hp N.val (by have := N.two_le; omega) N.coprime k = 1 →
    ∃ k' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp),
      awayIntegralMatrixResidue p hp N'.val (by have := N'.two_le; omega) N'.coprime k' = 1 ∧
        h * k.val * h⁻¹ = k'.val

include hp5 in
theorem fullMap_hecke_invariant (N N' : AwayRationalDrinfeldIndex p)
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (hH : AwayHeckeCondition p hp N N' h)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (hk : awayIntegralMatrixResidue p hp N.val (by have := N.two_le; omega) N.coprime k = 1) :
    fullMap p hp k.val ≫ fullMap p hp h ≫ awayIndependentRationalLimitProjection p N' =
      fullMap p hp h ≫ awayIndependentRationalLimitProjection p N' := by
  obtain ⟨k', hk', he⟩ := hH k hk
  have hmul : h * k.val = k'.val * h := by rw [← he]; group
  rw [← Category.assoc, ← awayIndependentRationalFullMatrixMap_mul p hp hp5, hmul,
    awayIndependentRationalFullMatrixMap_mul p hp hp5, Category.assoc,
    fullMap_principal_projection p hp hp5 k' N' hk']

/-- Cancelling a limit projection between maps of finite stages. -/
theorem stage_cancel_projection (h3p : Nat.Coprime 3 p) {M N' : AwayRationalDrinfeldIndex p}
    (X Y : Spec ((awayIndependentRationalRingDiagram p).obj M) ⟶
      Spec ((awayIndependentRationalRingDiagram p).obj N'))
    (hXY : awayIndependentRationalLimitProjection p M ≫ X =
      awayIndependentRationalLimitProjection p M ≫ Y) : X = Y := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective X
  obtain ⟨b, rfl⟩ := Spec.map_surjective Y
  have hab : a ≫ colimit.ι (awayIndependentRationalRingDiagram p) M =
      b ≫ colimit.ι (awayIndependentRationalRingDiagram p) M := by
    apply Spec.map_injective
    simp only [Spec.map_comp]
    exact hXY
  obtain ⟨l, hml, hml', he⟩ := exists_stage_eq p h3p N' a b hab
  have hsub : hml' = hml := Subsingleton.elim _ _
  rw [hsub] at he
  have hT : Spec.map ((awayIndependentRationalRingDiagram p).map hml) =
      awayIndependentRationalTransition p (leOfHom hml) := by
    rw [← awayIndependentRationalSchemeDiagram_map p (leOfHom hml)]
    rfl
  have hc := congrArg Spec.map he
  simp only [Spec.map_comp] at hc
  rw [hT] at hc
  have := awayIndependentRationalTransition_epi p (leOfHom hml)
  exact (cancel_epi _).mp hc

include hp5 in
/-- **Hecke maps between finite stages, away from `p`.** -/
theorem exists_stageHeckeAway (h3p : Nat.Coprime 3 p) (N N' : AwayRationalDrinfeldIndex p)
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (hH : AwayHeckeCondition p hp N N' h) :
    ∃ T : Spec ((awayIndependentRationalRingDiagram p).obj N) ⟶
        Spec ((awayIndependentRationalRingDiagram p).obj N'),
      awayIndependentRationalLimitProjection p N ≫ T =
        fullMap p hp h ≫ awayIndependentRationalLimitProjection p N' := by
  let g := Spec.preimage (fullMap p hp h ≫ awayIndependentRationalLimitProjection p N')
  obtain ⟨j, g', hg⟩ := exists_stage_factor p h3p N' g
  obtain ⟨M, hNM, hjM⟩ := (awayRationalDrinfeldIndex_isDirectedOrder p).directed N j
  let φ := awayIndependentRationalTransition p hjM ≫ Spec.map g'
  have hφ : awayIndependentRationalLimitProjection p M ≫ φ =
      fullMap p hp h ≫ awayIndependentRationalLimitProjection p N' := by
    simp only [φ]
    rw [awayIndependentRationalLimitProjection_compat_assoc]
    change Spec.map _ ≫ Spec.map g' = _
    rw [← Spec.map_comp, ← hg, Spec.map_preimage]
  have hinv : ∀ C : drinfeldReductionKernel (show N.toRational.val ≤ M.toRational.val from hNM),
      originalReductionKernelMap ℚ (show N.toRational.val ≤ M.toRational.val from hNM) N.three_dvd
        (awayIndependentRationalStage p M) C ≫ φ = φ := by
    intro C
    rw [← originalStageMatrixMap_eq_reductionKernelMap]
    obtain ⟨g0, hg0⟩ := awayPrincipalLevelFiniteKernelResidue_surjective p hp N.val M.val
      (by have := N.two_le; omega) (by have := M.two_le; omega) N.coprime M.coprime hNM C⁻¹
    let k := awayPrincipalLevelIntegralMatrixHom p hp N.val g0
    have hkM : awayIntegralMatrixResidue p hp M.val (by have := M.two_le; omega) M.coprime k =
        (C⁻¹).val := congrArg Subtype.val hg0
    have hkN : awayIntegralMatrixResidue p hp N.val (by have := N.two_le; omega) N.coprime k = 1 :=
      (awayIntegralMatrixResidue_eq_one_iff p hp N.val _ N.coprime k).mpr
        (awayPrincipalLevelIntegralMatrixHom_congruent p hp N.val g0)
    have hC : awayIntegralMatrixResidue p hp M.val (by have := M.two_le; omega) M.coprime k⁻¹ =
        C.val := by
      rw [map_inv, hkM, Subgroup.coe_inv, inv_inv]
    apply stage_cancel_projection p h3p
    have e1 := integralLimitMap_projection p hp k M
    rw [hC] at e1
    rw [← Category.assoc, ← e1, ← fullMap_integral p hp hp5, Category.assoc, hφ,
      fullMap_hecke_invariant p hp hp5 N N' h hH k hkN]
  obtain ⟨T, hT, _⟩ := originalPrescribedDrinfeld_quotient_descent ℚ
    (show N.toRational.val ≤ M.toRational.val from hNM) N.three_dvd
    (awayIndependentRationalStage p N) (awayIndependentRationalStage p M) φ hinv
  refine ⟨T, ?_⟩
  rw [← awayIndependentRationalLimitProjection_compat p hNM, Category.assoc]
  exact (congrArg (fun f => awayIndependentRationalLimitProjection p M ≫ f) hT).trans hφ

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.fullMap_principal_projection
#print axioms VasiuICM.StandardModularPeriodUniformization.awayIndependentRationalTransition_epi
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_stageHeckeAway
