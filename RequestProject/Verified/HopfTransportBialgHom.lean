import RequestProject.Verified.HopfStructureTransport

/-!
# The transported structure makes the equivalence a bialgebra map

`RequestProject/Verified/HopfStructureTransport.lean` transports a coalgebra,
bialgebra or Hopf structure along an algebra equivalence `e : C ≃ₐ[S] D`.  This
module records the expected compatibility: with the transported structure on
`C`, the equivalence `e` itself is a morphism of bialgebras, and hence — the
antipode being determined — of Hopf algebras.

Keeping this statement in a separate, fully general module matters in practice:
the definitional unfolding it needs is performed once, on abstract carriers,
instead of on the (very large) concrete coordinate algebras of the applications.
-/

open TensorProduct

universe u v w

namespace VasiuICM
namespace HopfTransport

section

variable {S : Type u} [CommRing S] {C : Type v} {D : Type w}
variable [CommRing C] [Algebra S C] [CommRing D] [HopfAlgebra S D] (e : C ≃ₐ[S] D)

/-- **With the transported Hopf structure, `e` is a morphism of bialgebras.** -/
noncomputable def transportBialgHom :
    letI := transportHopfAlgebra e
    C →ₐc[S] D :=
  letI := transportHopfAlgebra e
  { toFun := e
    map_add' _ _ := map_add _ _ _
    map_smul' _ _ := map_smul _ _ _
    map_one' := map_one _
    map_mul' _ _ := map_mul _ _ _
    counit_comp := rfl
    map_comp_comul := by
      refine LinearMap.ext fun z => ?_
      show TensorProduct.map e.toLinearMap e.toLinearMap (transportComul e z) = _
      rw [transportComul_apply]
      have h : ∀ w : D ⊗[S] D, TensorProduct.map e.toLinearMap e.toLinearMap
          (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap w) = w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
          show (e (e.symm a)) ⊗ₜ[S] (e (e.symm b)) = _
          rw [e.apply_symm_apply, e.apply_symm_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      rw [h]
      rfl }

theorem transportBialgHom_apply (x : C) :
    letI := transportHopfAlgebra e
    transportBialgHom e x = e x := rfl

theorem transportBialgHom_bijective :
    letI := transportHopfAlgebra e
    Function.Bijective (transportBialgHom e) := e.bijective

end

end HopfTransport
end VasiuICM
