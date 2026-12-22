import RequestProject.Vasiu.OriginalPrincipalRefinedAtlasModels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual finite common-principal overlap cover yields a literal
unit-ideal certificate in the actual overlap section ring. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
namespace AffinePrincipalOverlapData
variable {X : Scheme.{u}} {U V : X.affineOpens}

/-- The left principal coefficients restricted to the full actual overlap. -/
def overlapCoefficient (D : AffinePrincipalOverlapData U V) (i : D.points) :
    Γ(X,U.1 ⊓ V.1) :=
  (X.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left)).op) (D.left i)

theorem basicOpen_overlapCoefficient (D : AffinePrincipalOverlapData U V) (i : D.points) :
    X.basicOpen (D.overlapCoefficient i) = X.basicOpen (D.left i) := by
  rw [overlapCoefficient,Scheme.basicOpen_res]
  apply inf_eq_right.mpr
  exact le_inf (X.basicOpen_le (D.left i))
    ((D.sameOpen i).le.trans (X.basicOpen_le (D.right i)))

theorem overlapCoefficient_span_eq_top (D : AffinePrincipalOverlapData U V)
    (hUV : IsAffineOpen (U.1 ⊓ V.1)) :
    Ideal.span (Set.range D.overlapCoefficient) = ⊤ := by
  apply hUV.iSup_basicOpen_eq_self_iff.mp
  have hi : (⨆ z : Set.range D.overlapCoefficient, X.basicOpen z.1) =
      ⨆ i, X.basicOpen (D.overlapCoefficient i) := by
    apply le_antisymm
    · apply iSup_le
      rintro ⟨z,⟨i,rfl⟩⟩
      exact le_iSup (fun i => X.basicOpen (D.overlapCoefficient i)) i
    · apply iSup_le
      intro i
      exact le_iSup (fun z : Set.range D.overlapCoefficient => X.basicOpen z.1)
        ⟨D.overlapCoefficient i,⟨i,rfl⟩⟩
  rw [hi]
  simp_rw [D.basicOpen_overlapCoefficient]
  exact D.cover

end AffinePrincipalOverlapData
end VasiuICM
#print axioms VasiuICM.AffinePrincipalOverlapData.overlapCoefficient_span_eq_top
