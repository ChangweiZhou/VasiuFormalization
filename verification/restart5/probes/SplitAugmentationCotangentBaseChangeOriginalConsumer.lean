import RequestProject.Reuse.SplitAugmentationCotangentBaseChange
noncomputable section
open scoped TensorProduct
open TensorProduct
namespace VasiuICM
variable {R H S : Type*} [CommRing R] [CommRing H] [CommRing S] [Algebra R H] [Algebra R S]
example (ε : H →ₐ[R] R) :
    S ⊗[R] (RingHom.ker ε.toRingHom).Cotangent ≃ₗ[S]
      (RingHom.ker (baseChangedPrincipalAugmentation (D := S) ε).toRingHom).Cotangent :=
  splitAugmentationCotangentBaseChange ε

example
    (ε : H →ₐ[R] R) (s : S) (x : RingHom.ker ε.toRingHom) :
    splitAugmentationCotangentBaseChange (S := S) ε
      (s ⊗ₜ[R] (RingHom.ker ε.toRingHom).toCotangent x) =
      s • (RingHom.ker (baseChangedPrincipalAugmentation (D := S) ε).toRingHom).toCotangent
        ⟨1 ⊗ₜ[R] x.1, by
          change baseChangedPrincipalAugmentation ε (1 ⊗ₜ[R] x.1) = 0
          have hx : ε x.1 = 0 := x.property
          rw [baseChangedPrincipalAugmentation_tmul, hx, map_zero, mul_zero]⟩ :=
  splitAugmentationCotangentBaseChange_tmul_toCotangent ε s x
end VasiuICM
