import Mathlib.Algebra.Module.GradedModule

/-! The actual extension by zero of a natural-number grading to integral degrees. -/
noncomputable section
universe u v
open DirectSum
namespace VasiuICM
variable {A : Type u} [AddCommGroup A]
variable {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜]

def natGradingIntPiece : ℤ → AddSubgroup A
  | .ofNat n =>
      { carrier := 𝒜 n
        zero_mem' := zero_mem _
        add_mem' := fun hx hy => add_mem hx hy
        neg_mem' := fun hx => neg_mem hx }
  | .negSucc _ => ⊥

@[simp] theorem mem_natGradingIntPiece_nat (n : ℕ) (x : A) :
    x ∈ natGradingIntPiece 𝒜 (n : ℤ) ↔ x ∈ 𝒜 n := Iff.rfl

@[simp] theorem mem_natGradingIntPiece_negSucc (n : ℕ) (x : A) :
    x ∈ natGradingIntPiece 𝒜 (.negSucc n) ↔ x = 0 := Iff.rfl

def natGradingIntComponentInclusion (n : ℕ) :
    𝒜 n →+ ⨁ k : ℤ, natGradingIntPiece 𝒜 k :=
  (DirectSum.of (fun k => ↥(natGradingIntPiece 𝒜 k)) (n : ℤ)).comp
    { toFun := fun x => ⟨x,x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

def natGradingIntDecompose : A →+ ⨁ k : ℤ, natGradingIntPiece 𝒜 k :=
  (DirectSum.toAddMonoid (natGradingIntComponentInclusion 𝒜)).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

instance natGradingIntPiece_decomposition :
    DirectSum.Decomposition (natGradingIntPiece 𝒜) :=
  DirectSum.Decomposition.ofAddHom (natGradingIntPiece 𝒜)
    (natGradingIntDecompose 𝒜) (by
      apply AddMonoidHom.ext
      intro x
      have hh : (DirectSum.coeAddMonoidHom (natGradingIntPiece 𝒜)).comp
          (DirectSum.toAddMonoid (natGradingIntComponentInclusion 𝒜)) =
          DirectSum.coeAddMonoidHom 𝒜 := by
        apply DirectSum.addHom_ext
        intro n z
        simp [natGradingIntComponentInclusion]
      have h := DFunLike.congr_fun hh (DirectSum.decompose 𝒜 x)
      exact h.trans ((DirectSum.decompose 𝒜).left_inv x)) (by
      apply DirectSum.addHom_ext
      intro n z
      simp only [AddMonoidHom.comp_apply,AddMonoidHom.id_apply,
        DirectSum.coeAddMonoidHom_of]
      cases n with
      | ofNat n =>
          change DirectSum.toAddMonoid (natGradingIntComponentInclusion 𝒜)
            (DirectSum.decompose 𝒜 (z : A)) =
            DirectSum.of (fun k => ↥(natGradingIntPiece 𝒜 k)) (n : ℤ) z
          rw [DirectSum.decompose_of_mem 𝒜 z.property,DirectSum.toAddMonoid_of]
          rfl
      | negSucc n =>
          have hz : z = 0 := Subtype.ext z.property
          subst z
          simp)

end VasiuICM
#print axioms VasiuICM.natGradingIntPiece_decomposition
