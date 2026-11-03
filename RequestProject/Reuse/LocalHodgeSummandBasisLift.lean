import RequestProject.Reuse.LocalSurjectionBasisLift
import RequestProject.Reuse.LocalNormalDecompositionBases
import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction
import Mathlib.LinearAlgebra.Projection

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [Nontrivial B]
    (f : A →+* B) (hf : Function.Surjective f)
    (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "N" => ((l → B) × (t → B))
include hf

theorem localHodgeSummands_exists_basis_lift
    (V W : Submodule B N) (hVW : IsCompl V W) :
    ∃ r s : ℕ, ∃ bV : Module.Basis (Fin r) B V, ∃ bW : Module.Basis (Fin s) B W,
    ∃ b : Module.Basis (Fin r ⊕ Fin s) A P,
      (∀ i, finiteCoordinateReduction A B f l t (b (Sum.inl i)) = (bV i : N)) ∧
      (∀ i, finiteCoordinateReduction A B f l t (b (Sum.inr i)) = (bW i : N)) := by
  letI : IsLocalRing B := IsLocalRing.of_surjective' f hf
  let d : (V × W) ≃ₗ[B] N := Submodule.prodEquivOfIsCompl V W hVW
  obtain ⟨r,s,⟨bV⟩,⟨bW⟩⟩ := localNormalDecomposition_exists_finBases B N V W d
  let c : Module.Basis (Fin r ⊕ Fin s) B N := (bV.prod bW).map d
  obtain ⟨b,hb⟩ := localSurjection_exists_basis_lift A B f hf P N (l ⊕ t) (Fin r ⊕ Fin s)
    ((Pi.basisFun A l).prod (Pi.basisFun A t))
    ((Pi.basisFun B l).prod (Pi.basisFun B t))
    (finiteCoordinateReduction A B f l t) (finiteCoordinateReduction_basis A B f l t) c
  refine ⟨r,s,bV,bW,b,?_,?_⟩
  · intro i
    rw [hb]
    simp [c,d]
  · intro i
    rw [hb]
    simp [c,d]
end VasiuICM
