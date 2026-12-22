import RequestProject.Reuse.NormalCoordinateOriginalTensorOperatorComparison

-- UNCOMPILED: inverse squares for an already constructed window comparison.
noncomputable section
namespace VasiuICM
universe uR uX uY

theorem originalWindowEquiv_inverse_squares :
  ∀ (R : Type uR) [CommRing R] (X : Type uX) (Y : Type uY)
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (QX : Submodule R X) (QY : Submodule R Y)
    (σ : R →+* R) (FX : X →ₛₗ[σ] X) (DX : QX →ₛₗ[σ] X)
    (FY : Y →ₛₗ[σ] Y) (DY : QY →ₛₗ[σ] Y)
    (E : X ≃ₗ[R] Y) (EQ : QX ≃ₗ[R] QY),
    (∀ q : QX, (EQ q : Y) = E (q : X)) →
    (∀ x : X, E (FX x) = FY (E x)) →
    (∀ q : QX, E (DX q) = DY (EQ q)) →
    (∀ q : QY, (EQ.symm q : X) = E.symm (q : Y)) ∧
    (∀ y : Y, E.symm (FY y) = FX (E.symm y)) ∧
    (∀ q : QY, E.symm (DY q) = DX (EQ.symm q)) := by
  intro R _ X Y _ _ _ _ QX QY σ FX DX FY DY E EQ hcoe hF hD
  refine ⟨?_, ?_, ?_⟩
  · intro q
    apply E.injective
    simpa only [LinearEquiv.apply_symm_apply] using! (hcoe (EQ.symm q)).symm
  · intro y
    apply E.injective
    simpa only [LinearEquiv.apply_symm_apply] using! (hF (E.symm y)).symm
  · intro q
    apply E.injective
    simpa only [LinearEquiv.apply_symm_apply] using! (hD (EQ.symm q)).symm

end VasiuICM
