import RequestProject.Reuse.FiniteFieldPrimitiveIntegerLift

noncomputable section
namespace VasiuICM
open Polynomial
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [Finite k]
variable (S : Type*) [CommRing S]

/-- A ring map whose image contains a primitive finite-field generator is surjective. -/
theorem primitiveFiniteField_surjective :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    ∀ (f : S →+* k) (s : S) (α : k),
      IntermediateField.adjoin (ZMod p) {α} = ⊤ → f s = α → Function.Surjective f := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  intro f s α hα hs b
  have hspan : Algebra.adjoin (ZMod p) ({α} : Set k) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)).mp hα
  have hsurj : Function.Surjective (Polynomial.aeval α : (ZMod p)[X] →ₐ[ZMod p] k) :=
    (AlgHom.range_eq_top _).mp ((Algebra.adjoin_singleton_eq_range_aeval _ _).symm.trans hspan)
  obtain ⟨P, hP⟩ := hsurj b
  obtain ⟨G, hG⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective P
  refine ⟨(G.map (Int.castRingHom S)).eval s, ?_⟩
  have hm : (G.map (Int.castRingHom S)).map f = P.map (algebraMap (ZMod p) k) := by
    rw [← hG, Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext z
    simp
  rw [← Polynomial.eval_map_apply, hs, hm, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hP
end VasiuICM
#print axioms VasiuICM.primitiveFiniteField_surjective
