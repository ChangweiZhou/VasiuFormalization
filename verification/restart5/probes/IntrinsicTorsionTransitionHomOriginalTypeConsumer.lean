import RequestProject.Reuse.IntrinsicTorsionTransitionHom
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry
open VasiuICM VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{uConsumer}} (G : CommGroupSchemeOver S)
variable {m n : ℕ} (hmn : m ∣ n)
example : (G.torsion m).overObj ⟶ (G.torsion n).overObj := G.torsionInclusionOfDvdOver hmn
example : (G.torsionInclusionOfDvdOver hmn).left = G.torsionInclusionOfDvd hmn :=
  G.torsionInclusionOfDvdOver_left hmn
example : G.torsionInclusionOfDvdOver hmn ≫ G.torsionInclOver n = G.torsionInclOver m :=
  G.torsionInclusionOfDvdOver_comp_incl hmn
example : IsMonHom (G.torsionInclusionOfDvdOver hmn) := G.torsionInclusionOfDvdOver_isMonHom hmn
