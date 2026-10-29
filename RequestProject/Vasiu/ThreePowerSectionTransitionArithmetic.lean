import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Literal scheme-map arithmetic used to restrict the actual adjacent
higher-level parameter transition to the prescribed level-three cut. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R] (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem native_nsmul_val {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (P : SchemeHomOver t G.hom) :
    (G.toAnthropicRelativeGroupLaw.nsmul t n P).val = P.val ≫ G.mulByN n := by
  have h := congrArg (fun q : Over.mk t ⟶ G.overObj => q.left)
    (G.toAnthropicRelativeGroupLaw_nsmul t n P)
  exact h.trans (G.section_pow_left t P n)

theorem prescribedLower_of_adjacentTransition {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (u : T ⟶ T') (hu : u ≫ t' = t) (r : ℕ)
    (P : SchemeHomOver t G.hom) (P' : SchemeHomOver t' G.hom)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
    (hstep : u ≫ P'.val = (G.toAnthropicRelativeGroupLaw.nsmul t 3 P).val)
    (hlower : (G.toAnthropicRelativeGroupLaw.nsmul t (3^(r+1)) P).val = t ≫ P₀.val) :
    u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t' (3^r) P').val =
      (u ≫ t') ≫ P₀.val := by
  rw [G.native_nsmul_val, ← Category.assoc, hstep,
    G.native_nsmul_val, Category.assoc, ← G.mulByN_mul]
  rw [G.native_nsmul_val] at hlower
  have he : (3:ℕ) * 3^r = 3^(r+1) := by rw [pow_succ, Nat.mul_comm]
  rw [he,hlower,hu]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.prescribedLower_of_adjacentTransition
