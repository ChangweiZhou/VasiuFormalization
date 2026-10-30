import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Native finite Chinese remainder criterion for a family of surjective
ring maps. The input is actual pairwise comaximal kernels, not a supplied
quotient or a conclusion from field-point bijectivity. -/
noncomputable section
namespace VasiuICM

theorem ringMaps_pi_surjective_of_comaximal_kernels
    {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, CommRing (S i)]
    (f : ∀ i, R →+* S i) (hf : ∀ i, Function.Surjective (f i))
    (hcop : Pairwise (fun i j => IsCoprime (RingHom.ker (f i)) (RingHom.ker (f j)))) :
    Function.Surjective (fun r i => f i r) := by
  classical
  letI := Fintype.ofFinite ι
  intro a
  choose x hx using fun i => hf i (a i)
  obtain ⟨r,hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop x
  refine ⟨r,funext fun i => ?_⟩
  have hi := hr i
  change f i (r - x i) = 0 at hi
  rw [map_sub,sub_eq_zero] at hi
  exact hi.trans (hx i)

end VasiuICM
#print axioms VasiuICM.ringMaps_pi_surjective_of_comaximal_kernels
