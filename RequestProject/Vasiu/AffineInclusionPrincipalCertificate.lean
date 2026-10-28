import RequestProject.Vasiu.OriginalPrincipalOverlapUnitIdeal

/-! Every actual affine inclusion supplies its own finite principal
localization cover and literal restriction unit-ideal certificate. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

 theorem exists_affineInclusion_principal_certificate
    {X : Scheme.{u}} (U V : X.affineOpens) (hVU : V.1 ≤ U.1) :
    ∃ P : AffinePrincipalOverlapData U V,
      (∀ i, X.basicOpen (P.left i) ≤ V.1) ∧
      Ideal.span (Set.range (fun i =>
        (X.presheaf.map (homOfLE hVU).op) (P.left i))) = ⊤ := by
  classical
  have hUV : IsAffineOpen (U.1 ⊓ V.1) := by
    rw [inf_eq_right.mpr hVU]
    exact V.2
  let P := Classical.choice (nonempty_affinePrincipalOverlapData U V hUV)
  have hb (i : P.points) : X.basicOpen (P.left i) ≤ V.1 :=
    (P.sameOpen i).le.trans (X.basicOpen_le (P.right i))
  refine ⟨P,hb,?_⟩
  let f (i : P.points) := (X.presheaf.map (homOfLE hVU).op) (P.left i)
  have hf (i : P.points) : X.basicOpen (f i) = X.basicOpen (P.left i) := by
    dsimp only [f]
    rw [Scheme.basicOpen_res,inf_eq_right.mpr (hb i)]
  apply V.2.iSup_basicOpen_eq_self_iff.mp
  change (⨆ z : Set.range f, X.basicOpen z.1) = V.1
  have hi : (⨆ z : Set.range f, X.basicOpen z.1) =
      ⨆ i, X.basicOpen (f i) := by
    apply le_antisymm
    · apply iSup_le
      rintro ⟨z,⟨i,rfl⟩⟩
      exact le_iSup (fun i => X.basicOpen (f i)) i
    · apply iSup_le
      intro i
      exact le_iSup (fun z : Set.range f => X.basicOpen z.1) ⟨f i,⟨i,rfl⟩⟩
  rw [hi]
  simp_rw [hf]
  rw [P.cover,inf_eq_right.mpr hVU]

end VasiuICM
#print axioms VasiuICM.exists_affineInclusion_principal_certificate
