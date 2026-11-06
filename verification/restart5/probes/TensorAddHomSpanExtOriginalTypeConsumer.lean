import RequestProject.Reuse.TensorAddHomSpanExt
set_option pp.universes true
noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uJ uP uZ
variable (R : Type uR) [CommRing R]
  (J : Type uJ) [AddCommGroup J] [Module R J]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (Z : Type uZ) [AddCommGroup Z]
  (S : Set P) (hS : Submodule.span R S = ⊤)
  (f g : J ⊗[R] P →+ Z)
  (hfg : ∀ (z : J) (s : P), s ∈ S → f (z ⊗ₜ[R] s) = g (z ⊗ₜ[R] s))

include hS hfg in
example : f = g := tensorAddHom_ext_of_span R J P Z S hS f g hfg
include hS hfg in
example (t : J ⊗[R] P) : f t = g t := tensorAddHom_ext_of_span_apply R J P Z S hS f g hfg t
end VasiuICM
