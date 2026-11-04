import RequestProject.Reuse.OriginalWindowEquivInverseSquares

namespace VasiuICM
example :
  ∀ (R : Type*) [CommRing R] (X : Type*) (Y : Type*)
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
    (∀ q : QY, E.symm (DY q) = DX (EQ.symm q)) :=
  originalWindowEquiv_inverse_squares
end VasiuICM
