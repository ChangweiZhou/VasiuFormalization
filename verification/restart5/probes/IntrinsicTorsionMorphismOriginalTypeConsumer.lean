import RequestProject.Reuse.IntrinsicTorsionMorphism
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry
open VasiuICM VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{uConsumer}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f] (n : ℕ)
example : G.mulByN n ≫ f.left = f.left ≫ H.mulByN n := mulByN_comp_groupHom G H f n
example : (G.torsion n).carrier ⟶ (H.torsion n).carrier := intrinsicTorsionHom G H f n
example : intrinsicTorsionHom G H f n ≫ H.torsionIncl n = G.torsionIncl n ≫ f.left :=
  intrinsicTorsionHom_incl G H f n
example : intrinsicTorsionHom G H f n ≫ (H.torsion n).hom = (G.torsion n).hom :=
  intrinsicTorsionHom_over G H f n
example : (intrinsicTorsionHomOver G H f n).left = intrinsicTorsionHom G H f n := rfl
example : intrinsicTorsionHomOver G H f n ≫ H.torsionInclOver n = G.torsionInclOver n ≫ f :=
  intrinsicTorsionHomOver_comp_incl G H f n
example : IsMonHom (intrinsicTorsionHomOver G H f n) := intrinsicTorsionHomOver_isMonHom G H f n
example (a : (G.torsion n).carrier ⟶ (H.torsion n).carrier)
    (ha : a ≫ H.torsionIncl n = G.torsionIncl n ≫ f.left) : a = intrinsicTorsionHom G H f n :=
  intrinsicTorsionHom_unique G H f n a ha
example : intrinsicTorsionHom G G (𝟙 G.overObj) n = 𝟙 (G.torsion n).carrier :=
  intrinsicTorsionHom_id G n
example (K : CommGroupSchemeOver S) (g : H.overObj ⟶ K.overObj) [IsMonHom g] :
    intrinsicTorsionHom G H f n ≫ intrinsicTorsionHom H K g n = intrinsicTorsionHom G K (f ≫ g) n :=
  intrinsicTorsionHom_comp G H f n K g
example {m : ℕ} (hmn : m ∣ n) :
    G.torsionInclusionOfDvd hmn ≫ intrinsicTorsionHom G H f n =
      intrinsicTorsionHom G H f m ≫ H.torsionInclusionOfDvd hmn :=
  intrinsicTorsionHom_transition G H f n hmn
