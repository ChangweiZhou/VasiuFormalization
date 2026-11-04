import RequestProject.Reuse.MatrixIndependentChangeCokernel
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (ι : Type*) [Fintype ι] [DecidableEq ι]
      (Φ D L R Li Ri : Matrix ι ι A),
      L * Li = 1 → Li * L = 1 → R * Ri = 1 → Ri * R = 1 →
      D = L * Φ * R →
      ∃ C : ((ι → A) ⧸ LinearMap.range Φ.mulVecLin) ≃ₗ[A]
          ((ι → A) ⧸ LinearMap.range D.mulVecLin),
        ∀ x : ι → A, C (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (L.mulVec x) :=
  matrixIndependentChange_exists_cokernelEquiv
end VasiuICM
