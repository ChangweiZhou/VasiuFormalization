import Mathlib.RingTheory.Kaehler.Basic

/-! Exact generator readback for the image of a native tensor diagonal ideal.
This is used to identify the concrete original finite-stage relation ideals. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (R S B : Type*) [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B]

theorem diagonalIdeal_tensorMap (f : S →ₐ[R] B) :
    (KaehlerDifferential.ideal R S).map (Algebra.TensorProduct.map f f).toRingHom =
      Ideal.span (Set.range fun s : S =>
        (1 : B) ⊗ₜ[R] f s - f s ⊗ₜ[R] (1 : B)) := by
  rw [← KaehlerDifferential.span_range_eq_ideal,Ideal.map_span,← Set.range_comp]
  apply congrArg (fun g : S → B ⊗[R] B => Ideal.span (Set.range g))
  funext s
  change (Algebra.TensorProduct.map f f)
    ((1 : S) ⊗ₜ[R] s - s ⊗ₜ[R] (1 : S)) =
      (1 : B) ⊗ₜ[R] f s - f s ⊗ₜ[R] (1 : B)
  simp only [map_sub,Algebra.TensorProduct.map_tmul,map_one]

end VasiuICM
#print axioms VasiuICM.diagonalIdeal_tensorMap
