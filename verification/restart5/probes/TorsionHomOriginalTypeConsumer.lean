import RequestProject.Crystalline.TorsionHom
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry
open VasiuICM VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{uConsumer}} (G : CommGroupSchemeOver S) (n : ℕ)
example : (G.torsion n).overObj ⟶ G.overObj := G.torsionInclOver n
example : (G.torsionInclOver n).left = G.torsionIncl n := G.torsionInclOver_left n
example : IsMonHom (G.torsionInclOver n) := inferInstance
example (k : ℕ) : (G.torsion n).mulByN k ≫ G.torsionIncl n =
    G.torsionIncl n ≫ G.mulByN k := G.torsion_mulByN_comp_torsionIncl n k
example : (G.torsion n).one ≫ G.torsionIncl n = G.one :=
  G.torsion_one_comp_torsionIncl n
example : IsSplitMono G.one := inferInstance
example : Mono (G.torsionIncl n) := inferInstance
example : (G.torsion n).mulByN n = (G.torsion n).hom ≫ (G.torsion n).one :=
  G.torsion_mulByN_self n
