import RequestProject.Vasiu.StandardModularGL2PrincipalLevel
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleCompactness

/-!
# Compact-open modular principal levels

This module proves the actual principal congruence subgroup of represented
`GL₂(A_f)` is compact open.  For nonzero `N`, multiplication by `N` on the
finite adeles is multiplication by a unit and hence a homeomorphism.  Thus the
ideal `N · ∏_v Z_v` is compact open.  The matrix congruence locus is a finite
intersection of inverse images of that ideal under coordinate-difference
maps.  It is also closed because the ideal is an open additive subgroup.

Compactness then follows by intersecting this closed congruence locus with the
already constructed compact integral `GL₂(A_f)` level.
-/

namespace VasiuICM

/-- The unit in the finite adeles induced by a nonzero natural number. -/
noncomputable def finiteAdeleNatUnit (N : ℕ) (hN : N ≠ 0) :
    RationalFiniteAdeleRingˣ :=
  Units.map (algebraMap ℚ RationalFiniteAdeleRing).toMonoidHom
    (Units.mk0 (N : ℚ) (by exact_mod_cast hN))

@[simp]
theorem coe_finiteAdeleNatUnit (N : ℕ) (hN : N ≠ 0) :
    (finiteAdeleNatUnit N hN : RationalFiniteAdeleRing) = N := by
  simp [finiteAdeleNatUnit]

/-- The set-theoretic ideal `N · ∏_v Z_v` inside the finite adeles. -/
def finiteAdeleIntegralMultipleSet (N : ℕ) : Set RationalFiniteAdeleRing :=
  {x | finiteAdeleIntegralMultiple N x}

/-- The ideal of integral finite-adele multiples of `N` as an additive
subgroup. -/
def finiteAdeleIntegralMultipleAddSubgroup (N : ℕ) :
    AddSubgroup RationalFiniteAdeleRing where
  carrier := finiteAdeleIntegralMultipleSet N
  zero_mem' := FiniteAdeleIntegralMultiple.zero N
  add_mem' := FiniteAdeleIntegralMultiple.add
  neg_mem' := FiniteAdeleIntegralMultiple.neg

theorem finiteAdeleIntegralMultipleSet_eq_image
    (N : ℕ) (hN : N ≠ 0) :
    finiteAdeleIntegralMultipleSet N =
      (Homeomorph.smul (finiteAdeleNatUnit N hN)) ''
        rationalFiniteAdeleIntegralSet := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [Units.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [Units.smul_def]⟩

theorem finiteAdeleIntegralMultipleSet_isOpen
    (N : ℕ) (hN : N ≠ 0) :
    IsOpen (finiteAdeleIntegralMultipleSet N) := by
  rw [finiteAdeleIntegralMultipleSet_eq_image N hN]
  exact (Homeomorph.smul (finiteAdeleNatUnit N hN)).isOpenMap _
    rationalFiniteAdeleIntegralSet_isOpen

theorem finiteAdeleIntegralMultipleSet_isCompact
    (N : ℕ) (hN : N ≠ 0) :
    IsCompact (finiteAdeleIntegralMultipleSet N) := by
  rw [finiteAdeleIntegralMultipleSet_eq_image N hN]
  exact (Homeomorph.smul (finiteAdeleNatUnit N hN)).isCompact_image.mpr
    rationalFiniteAdeleIntegralSet_isCompact

theorem finiteAdeleIntegralMultipleSet_isClosed
    (N : ℕ) (hN : N ≠ 0) :
    IsClosed (finiteAdeleIntegralMultipleSet N) := by
  exact AddSubgroup.isClosed_of_isOpen
    (finiteAdeleIntegralMultipleAddSubgroup N)
    (finiteAdeleIntegralMultipleSet_isOpen N hN)

/-- The represented matrix-coordinate locus congruent to the identity modulo
`N`, before intersecting with the integral `GL₂` subgroup. -/
def generalLinearTwoPrincipalCongruenceLocus (N : ℕ) :
    Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
  {g | ∀ i j : Fin 2,
    finiteAdeleIntegralMultiple N
      (g (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) -
        if i = j then 1 else 0)}

theorem generalLinearTwoFiniteAdelePrincipalLevel_coe
    (N : ℕ) :
    (generalLinearTwoFiniteAdelePrincipalLevel N :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)) =
      (generalLinearTwoFiniteAdeleIntegralLevel :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)) ∩
      generalLinearTwoPrincipalCongruenceLocus N := by
  ext g
  rfl

theorem generalLinearTwoPrincipalCongruenceLocus_isOpen
    (N : ℕ) (hN : N ≠ 0) :
    @IsOpen
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoPrincipalCongruenceLocus N) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  rw [show generalLinearTwoPrincipalCongruenceLocus N =
      (⋂ i : Fin 2, ⋂ j : Fin 2,
        {g : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing |
          g (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) -
              (if i = j then 1 else 0) ∈
            finiteAdeleIntegralMultipleSet N}) by
      ext g
      simp [generalLinearTwoPrincipalCongruenceLocus,
        finiteAdeleIntegralMultipleSet]]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact (finiteAdeleIntegralMultipleSet_isOpen N hN).preimage
    ((AffineGroupHopf.Points.evaluation_continuous
      GeneralLinearTwoFiniteAdeleGroup RationalFiniteAdeleRing
      (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)).sub continuous_const)

theorem generalLinearTwoPrincipalCongruenceLocus_isClosed
    (N : ℕ) (hN : N ≠ 0) :
    @IsClosed
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoPrincipalCongruenceLocus N) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  rw [show generalLinearTwoPrincipalCongruenceLocus N =
      (⋂ i : Fin 2, ⋂ j : Fin 2,
        {g : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing |
          g (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) -
              (if i = j then 1 else 0) ∈
            finiteAdeleIntegralMultipleSet N}) by
      ext g
      simp [generalLinearTwoPrincipalCongruenceLocus,
        finiteAdeleIntegralMultipleSet]]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact (finiteAdeleIntegralMultipleSet_isClosed N hN).preimage
    ((AffineGroupHopf.Points.evaluation_continuous
      GeneralLinearTwoFiniteAdeleGroup RationalFiniteAdeleRing
      (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)).sub continuous_const)

theorem generalLinearTwoFiniteAdelePrincipalLevel_isOpen
    (N : ℕ) (hN : N ≠ 0) :
    @IsOpen
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoFiniteAdelePrincipalLevel N :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  rw [generalLinearTwoFiniteAdelePrincipalLevel_coe]
  exact generalLinearTwoFiniteAdeleIntegralLevel_isOpen.inter
    (generalLinearTwoPrincipalCongruenceLocus_isOpen N hN)

theorem generalLinearTwoFiniteAdelePrincipalLevel_isCompact
    (N : ℕ) (hN : N ≠ 0) :
    @IsCompact
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoFiniteAdelePrincipalLevel N :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  rw [generalLinearTwoFiniteAdelePrincipalLevel_coe]
  exact generalLinearTwoFiniteAdeleIntegralLevel_isCompact.inter_right
    (generalLinearTwoPrincipalCongruenceLocus_isClosed N hN)

/-- The packaged represented principal level is compact open for every valid
prime-to-`p` principal-level index. -/
theorem modularPrincipalFiniteAdelicLevel_isCompactOpen {p : ℕ}
    (c : ModularPrincipalLevelIndex p) :
    FiniteAdelicLevel.IsCompactOpen
      (⟨generalLinearTwoFiniteAdelePrincipalLevel c.1⟩ :
        FiniteAdelicLevel GeneralLinearTwoFiniteAdeleGroup) :=
  ⟨generalLinearTwoFiniteAdelePrincipalLevel_isCompact c.1 c.ne_zero,
    generalLinearTwoFiniteAdelePrincipalLevel_isOpen c.1 c.ne_zero⟩

end VasiuICM
