import RequestProject.Vasiu.CMReciprocityAlgebra
import RequestProject.Vasiu.CMResidueRep
import RequestProject.Vasiu.StageCanonicalModel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Reciprocity at CM points from the main theorem of complex multiplication

`stage_satisfiesReciprocity`: if `CMMainTheorem` holds, the complex uniformization of every finite
level satisfies the reciprocity law of `CanonicalShimuraModel.IsCanonicalModel`.
`stage_isCanonicalModel_of_cmMainTheorem` is then the canonical model with that single input.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TensorProduct
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction CanonicalShimuraModel
open GeneralLinearTwoAwayFromPCompactness PeriodSeries StandardModularHodgePeriod

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

/-- The rational vector `C e_j / N`. -/
def resVec {N : ℕ} (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (j : Fin 2) : Fin 2 → ℚ :=
  fun i => (((C : Matrix (Fin 2) (Fin 2) (ZMod N)) i j).val : ℚ) / N

theorem residueCoord_eq {N : ℕ} (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (i j : Fin 2) :
    residueCoord C i j = ((resVec C j i : ℚ) : ℝ) := by
  simp [residueCoord, resVec]

/-- The integral factor of `G`. -/
def intFactor (G : FiniteAdeleMatrixGL2) : generalLinearTwoMatrixIntegralSubgroup :=
  ⟨rationalAdelicLatticeIntegralFactor G, rationalAdelicLatticeIntegralFactor_integral G⟩

/-- **Torsion values from the main theorem.** -/
theorem sigma_torsion (hM : CMMainTheorem) (P : ModularCMPoint)
    (j : AlgebraicClosure P.E →+* ℂ)
    (hj : ∀ e : P.E, j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e)
    (τ : AlgebraicClosure P.E ≃ₐ[P.E] AlgebraicClosure P.E) (σ : ComplexGalois)
    (hσ : ∀ x, σ (j x) = j (τ x)) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ)
    (hs : (QuotientGroup.mk (τ : Field.absoluteGaloisGroup P.E) :
        Field.absoluteGaloisGroupAbelianization P.E) = TauCetiBridge.finiteArtinMap P.E s)
    (G : FiniteAdeleMatrixGL2) :
    let G' := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) * G
    ∃ c : ℂ, c ≠ 0 ∧
      σ (hodgePair P.J (rationalAdelicLatticeBasisChange G)).g₂ =
        c ^ 4 * (hodgePair P.J (rationalAdelicLatticeBasisChange G')).g₂ ∧
      ∀ (N : ℕ) (hN : 2 ≤ N) (hNp : Nat.Coprime N p) (jj : Fin 2),
        σ (latX P.J (rationalAdelicLatticeBasisChange G)
            (resVec (awayIntegralMatrixResidue p hp N (by omega) hNp
              (fullIntegralAwayMatrixRestriction p hp (intFactor G))) jj)) =
          c ^ 2 * latX P.J (rationalAdelicLatticeBasisChange G')
            (resVec (awayIntegralMatrixResidue p hp N (by omega) hNp
              (fullIntegralAwayMatrixRestriction p hp (intFactor G'))) jj) ∧
        σ (latY P.J (rationalAdelicLatticeBasisChange G)
            (resVec (awayIntegralMatrixResidue p hp N (by omega) hNp
              (fullIntegralAwayMatrixRestriction p hp (intFactor G))) jj)) =
          c ^ 3 * latY P.J (rationalAdelicLatticeBasisChange G')
            (resVec (awayIntegralMatrixResidue p hp N (by omega) hNp
              (fullIntegralAwayMatrixRestriction p hp (intFactor G'))) jj) := by
  intro G'
  obtain ⟨c, hc, hg2, -, hval⟩ := hM P j hj τ σ hσ s hs G
  refine ⟨c, hc, hg2, fun N hN hNp jj => ?_⟩
  have h1 := isLatticeRep_residue p hp (rationalAdelicLatticeBasisChange G) (intFactor G) N
    (by omega) hNp jj
  rw [show rationalMatrixToFiniteAdeles (rationalAdelicLatticeBasisChange G) * (intFactor G).val = G
    from rationalAdelicLatticeLeftFactor_factorization G] at h1
  have h2 := isLatticeRep_residue p hp (rationalAdelicLatticeBasisChange G') (intFactor G') N
    (by omega) hNp jj
  rw [show rationalMatrixToFiniteAdeles (rationalAdelicLatticeBasisChange G') * (intFactor G').val = G'
    from rationalAdelicLatticeLeftFactor_factorization G'] at h2
  have hnot : hodgeVec P.J (((rationalAdelicLatticeBasisChange G) : Matrix (Fin 2) (Fin 2) ℚ).mulVec
      (resVec (awayIntegralMatrixResidue p hp N (by omega) hNp
        (fullIntegralAwayMatrixRestriction p hp (intFactor G))) jj)) ∉
        (latticePair P.J G).lattice := by
    intro hmem
    obtain ⟨m, n, hm, hn⟩ := exists_int_of_hodgeVec_mem_lattice P.J _ _ hmem
    exact residue_col_not_int hN _ jj ⟨m, n, hm, hn⟩
  obtain ⟨hx, hy⟩ := hval _ _ _ h1 h2 hnot
  refine ⟨hx, ?_⟩
  show σ ((latticePair P.J G).derivWeierstrassP _ / 2) =
    c ^ 3 * ((latticePair P.J G').derivWeierstrassP _ / 2)
  rw [map_div₀]
  rw [show σ (2 : ℂ) = 2 from map_ofNat σ 2]
  have hy' : σ ((latticePair P.J G).derivWeierstrassP (hodgeVec P.J
      (((rationalAdelicLatticeBasisChange G) : Matrix (Fin 2) (Fin 2) ℚ).mulVec
        (resVec (awayIntegralMatrixResidue p hp N (by omega) hNp
          (fullIntegralAwayMatrixRestriction p hp (intFactor G))) jj)))) =
      c ^ 3 * (latticePair P.J G').derivWeierstrassP (hodgeVec P.J
        (((rationalAdelicLatticeBasisChange G') : Matrix (Fin 2) (Fin 2) ℚ).mulVec
          (resVec (awayIntegralMatrixResidue p hp N (by omega) hNp
            (fullIntegralAwayMatrixRestriction p hp (intFactor G'))) jj))) := hy
  rw [hy']
  ring

theorem stageValue_sigma (hM : CMMainTheorem) (i : AwayRationalDrinfeldIndex p)
    (P : ModularCMPoint)
    (j : AlgebraicClosure P.E →+* ℂ)
    (hj : ∀ e : P.E, j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e)
    (τ : AlgebraicClosure P.E ≃ₐ[P.E] AlgebraicClosure P.E) (σ : ComplexGalois)
    (hσ : ∀ x, σ (j x) = j (τ x)) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ)
    (hs : (QuotientGroup.mk (τ : Field.absoluteGaloisGroup P.E) :
        Field.absoluteGaloisGroupAbelianization P.E) = TauCetiBridge.finiteArtinMap P.E s)
    (G : FiniteAdeleMatrixGL2) :
    let G' := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) * G
    σ.toRingHom.comp (stageValue p hp h3p i (conjPoint P.J (rationalAdelicLatticeBasisChange G))
        (fullIntegralAwayMatrixRestriction p hp (intFactor G))) =
      stageValue p hp h3p i (conjPoint P.J (rationalAdelicLatticeBasisChange G'))
        (fullIntegralAwayMatrixRestriction p hp (intFactor G')) := by
  intro G'
  obtain ⟨c, hc, hg2, hT⟩ := sigma_torsion p hp hM P j hj τ σ hσ s hs G
  set q := rationalAdelicLatticeBasisChange G
  set q' := rationalAdelicLatticeBasisChange G'
  set k1 := fullIntegralAwayMatrixRestriction p hp (intFactor G)
  set k2 := fullIntegralAwayMatrixRestriction p hp (intFactor G')
  have E1 := stageValue_explicit p hp h3p i (conjPoint P.J q) k1
  have E2 := stageValue_explicit p hp h3p i (conjPoint P.J q') k2
  simp only [residueCoord_eq] at E1 E2
  have h3 : (2 : ℕ) ≤ 3 := by norm_num
  have hNi : 2 ≤ i.val := i.two_le
  obtain ⟨a0, b0⟩ := hT 3 h3 h3p 0
  obtain ⟨a1, b1⟩ := hT 3 h3 h3p 1
  obtain ⟨c0, d0⟩ := hT i.val hNi i.coprime 0
  obtain ⟨c1, d1⟩ := hT i.val hNi i.coprime 1
  -- the values of `c` and `b + c`
  have hX : ∀ (x x' : Fin 2 → ℚ),
      σ (latX P.J q x) = c ^ 2 * latX P.J q' x' →
      σ (nX ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 0) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 0) 1)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 1) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 1) 1) (x 0) (x 1)
          (period (conjPoint P.J q))) =
        nX ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 0) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 0) 1)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 1) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 1) 1) (x' 0) (x' 1)
          (period (conjPoint P.J q')) := by
    intro x x' hx
    rw [nX_period_eq, nX_period_eq]
    exact map_deuringX_of_scale σ.toRingHom hc hg2 a0 b0 a1 b1 hx
  have hY : ∀ (x x' : Fin 2 → ℚ),
      σ (latX P.J q x) = c ^ 2 * latX P.J q' x' →
      σ (latY P.J q x) = c ^ 3 * latY P.J q' x' →
      σ (nY ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 0) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 0) 1)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 1) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1) 1) 1) (x 0) (x 1)
          (period (conjPoint P.J q))) =
        nY ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 0) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 0) 1)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 1) 0)
          ((resVec (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2) 1) 1) (x' 0) (x' 1)
          (period (conjPoint P.J q')) := by
    intro x x' hx hy
    rw [nY_period_eq, nY_period_eq]
    exact map_deuringY_of_scale σ.toRingHom hc hg2 a0 b0 a1 b1 hx hy
  set phi1 : StandardModularFineLevelThreeScheme.CoordinateRing →+* ℂ :=
    (residualPeriodClassifyingMap (conjPoint P.J q)
      (awayIntegralMatrixResidue p hp 3 (by decide) h3p k1)).toRingHom
  set phi2 : StandardModularFineLevelThreeScheme.CoordinateRing →+* ℂ :=
    (residualPeriodClassifyingMap (conjPoint P.J q')
      (awayIntegralMatrixResidue p hp 3 (by decide) h3p k2)).toRingHom
  have hphi : σ.toRingHom.comp phi1 = phi2 := by
    have e1 := E1.2.2.2.1
    have e2 := E2.2.2.2.1
    have f1 := E1.2.2.1
    have f2 := E2.2.2.1
    rw [map_add, f1] at e1
    rw [map_add, f2] at e2
    apply levelThree_ringHom_ext
    · change σ (phi1 _) = phi2 _
      rw [show phi1 StandardModularFineLevelThreeScheme.b = _ from eq_sub_of_add_eq e1,
        show phi2 StandardModularFineLevelThreeScheme.b = _ from eq_sub_of_add_eq e2, map_sub,
        hY _ _ a1 b1, hX _ _ a1]
    · change σ (phi1 _) = phi2 _
      exact (congrArg σ f1).trans ((hX _ _ a1).trans f2.symm)
  have hS := StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.subring_eq_top _
    ((σ.toRingHom.comp (stageValue p hp h3p i (conjPoint P.J q) k1)).eqLocus
      (stageValue p hp h3p i (conjPoint P.J q') k2))
    (fun a => by
      change σ (stageValue p hp h3p i (conjPoint P.J q) k1 _) =
        stageValue p hp h3p i (conjPoint P.J q') k2 _
      rw [E1.2.2.2.2.1, E2.2.2.2.2.1]
      exact RingHom.congr_fun hphi a)
    (by
      change σ (stageValue p hp h3p i (conjPoint P.J q) k1 _) =
        stageValue p hp h3p i (conjPoint P.J q') k2 _
      rw [E1.2.2.2.2.2.1, E2.2.2.2.2.2.1]
      exact hX _ _ c0)
    (by
      change σ (stageValue p hp h3p i (conjPoint P.J q) k1 _) =
        stageValue p hp h3p i (conjPoint P.J q') k2 _
      rw [E1.2.2.2.2.2.2.1, E2.2.2.2.2.2.2.1]
      exact hY _ _ c0 d0)
    (by
      change σ (stageValue p hp h3p i (conjPoint P.J q) k1 _) =
        stageValue p hp h3p i (conjPoint P.J q') k2 _
      rw [E1.2.2.2.2.2.2.2.1, E2.2.2.2.2.2.2.2.1]
      exact hX _ _ c1)
    (by
      change σ (stageValue p hp h3p i (conjPoint P.J q) k1 _) =
        stageValue p hp h3p i (conjPoint P.J q') k2 _
      rw [E1.2.2.2.2.2.2.2.2, E2.2.2.2.2.2.2.2.2]
      exact hY _ _ c1 d1)
  ext f
  have : f ∈ (σ.toRingHom.comp (stageValue p hp h3p i (conjPoint P.J q) k1)).eqLocus
      (stageValue p hp h3p i (conjPoint P.J q') k2) := hS ▸ Subring.mem_top f
  exact this

theorem stagePoint_eq_spec (i : AwayRationalDrinfeldIndex p) (J : HodgeDomain)
    (G : FiniteAdeleMatrixGL2) :
    fullAdelicOriginalStagePoint p hp h3p i J G =
      Spec.map (CommRingCat.ofHom (stageValue p hp h3p i
        (conjPoint J (rationalAdelicLatticeBasisChange G))
        (fullIntegralAwayMatrixRestriction p hp (intFactor G)))) := by
  rw [fullAdelicOriginalStagePoint_of_factorization p hp h3p i J G
    (rationalAdelicLatticeBasisChange G) (intFactor G)
    (rationalAdelicLatticeLeftFactor_factorization G)]
  exact awayPeriodOriginalStagePoint_eq_spec p hp h3p i _ _

/-- **Reciprocity at every finite level from the main theorem of complex multiplication.** -/
theorem stage_satisfiesReciprocity (hM : CMMainTheorem) (i : AwayRationalDrinfeldIndex p) :
    SatisfiesReciprocity (stageUniformization p hp h3p i) := by
  intro P j hj τ σ hσ s hs a
  apply Subtype.ext
  change σ • ((stageUniformization p hp h3p i).equiv
      (shimuraPoint (generalLinearTwoFiniteAdelePrincipalLevel i.val) P.J a)).1 = _
  rw [stageUniformization_shimuraPoint, stageUniformization_shimuraPoint, map_mul,
    stagePoint_eq_spec, stagePoint_eq_spec]
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact stageValue_sigma p hp h3p hM i P j hj τ σ hσ s hs _

variable (hp5 : 5 ≤ p)

include hp5 in
/-- **The finite-level moduli schemes are the canonical model, given the main theorem of complex
multiplication.** -/
theorem stage_isCanonicalModel_of_cmMainTheorem (hM : CMMainTheorem) :
    IsCanonicalModel (stageLevels p) (stageModel p) (stageModelUniformization p hp h3p) :=
  stage_isCanonicalModel_of_reciprocity p hp h3p hp5 (stage_satisfiesReciprocity p hp h3p hM)

end VasiuICM.StandardModularPeriodUniformization
