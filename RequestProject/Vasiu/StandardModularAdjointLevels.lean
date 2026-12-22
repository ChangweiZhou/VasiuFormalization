import RequestProject.Vasiu.StandardModularFixedPAdicCompatibility
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleLevel
import RequestProject.Vasiu.StandardModularAdjointCompactness

/-!
# Standard modular adjoint levels

The represented adjoint group is a closed subgroup of `GL_3` through the
conjugation action on `sl_2`.  Its standard integral levels are the inverse
images of the integral `GL_3` levels in `PGL_2(Q_p)`, `PGL_2(A_f)`, and
`PGL_2(A_f^p)`.  They are compact open, and integrality of the adjoint
representation proves the three cover-to-adjoint compatibilities.
-/

namespace VasiuICM

/-- The integral adjoint level in `PGL_2(Q_p)`. -/
noncomputable def standardModularAdjointPAdicLevel
    (p : ℕ) (hp : p.Prime) :
    PAdicLevel p hp ModularCurveShimura.adjointGroup := by
  letI : Fact p.Prime := ⟨hp⟩
  exact StandardModularAdjointCompactness.PAdic.level p

/-- The standard integral adjoint level at `p` is compact open. -/
theorem standardModularAdjointPAdicLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (standardModularAdjointPAdicLevel p hp).IsCompactOpen := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa [standardModularAdjointPAdicLevel] using!
    StandardModularAdjointCompactness.PAdic.level_isCompactOpen p

/-- The quotient map carries the fixed cover p-adic level into the integral
adjoint level. -/
theorem standardModularCoverPAdicLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) :
    (fixedCoverPAdicLevel p hp).MapsTo
      (standardModularAdjointPAdicLevel p hp)
      GL2Adjoint.adjointQuotient := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa [standardModularAdjointPAdicLevel] using!
    StandardModularAdjointCompactness.PAdic.cover_mapsTo_level p

/-- The integral adjoint level in `PGL_2(A_f)`. -/
noncomputable def standardModularAdjointFiniteAdelicLevel :
    FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  StandardModularAdjointCompactness.FiniteAdele.level

/-- The standard full finite-adelic adjoint level is compact open. -/
theorem standardModularAdjointFiniteAdelicLevel_isCompactOpen :
    standardModularAdjointFiniteAdelicLevel.IsCompactOpen := by
  simpa [standardModularAdjointFiniteAdelicLevel] using!
    StandardModularAdjointCompactness.FiniteAdele.level_isCompactOpen

/-- The quotient map carries the fixed full finite-adelic cover level into
the integral adjoint level. -/
theorem standardModularCoverFiniteAdelicLevel_mapsTo_adjoint :
    standardModularCoverFiniteAdelicLevel.MapsTo
      standardModularAdjointFiniteAdelicLevel
      GL2Adjoint.adjointQuotient := by
  simpa [standardModularAdjointFiniteAdelicLevel] using!
    StandardModularAdjointCompactness.FiniteAdele.cover_mapsTo_level

/-- The integral adjoint level in `PGL_2(A_f^p)`. -/
noncomputable def standardModularAdjointAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp ModularCurveShimura.adjointGroup :=
  StandardModularAdjointCompactness.AwayFromP.level p hp

/-- The standard adjoint level away from `p` is compact open. -/
theorem standardModularAdjointAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (standardModularAdjointAwayFromPLevel p hp).IsCompactOpen := by
  simpa [standardModularAdjointAwayFromPLevel] using!
    StandardModularAdjointCompactness.AwayFromP.level_isCompactOpen p hp

/-- The quotient map carries the direct integral cover level onto its adjoint
image level. -/
theorem standardModularCoverAwayFromPLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) :
    (standardModularCoverAwayFromPLevel p hp).MapsTo
      (standardModularAdjointAwayFromPLevel p hp)
      GL2Adjoint.adjointQuotient := by
  simpa [standardModularCoverAwayFromPLevel,
    standardModularAdjointAwayFromPLevel] using
    StandardModularAdjointCompactness.AwayFromP.cover_mapsTo_level p hp

end VasiuICM
