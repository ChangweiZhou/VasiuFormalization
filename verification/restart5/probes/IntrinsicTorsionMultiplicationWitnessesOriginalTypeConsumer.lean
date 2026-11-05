import RequestProject.Reuse.IntrinsicTorsionMultiplicationWitnesses
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry
open VasiuICM VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{uConsumer}}
example (G : CommGroupSchemeOver S) (n m : ℕ) :
    intrinsicTorsionHom G G (G.mulByNOver m) n = (G.torsion n).mulByN m :=
  intrinsicTorsionHom_mulByN G n m
example (G H : CommGroupSchemeOver S)
    (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (h : H.overObj ⟶ G.overObj) [IsMonHom h]
    (n m : ℕ) (hf : f ≫ h = G.mulByNOver m) :
    intrinsicTorsionHom G H f n ≫ intrinsicTorsionHom H G h n = (G.torsion n).mulByN m :=
  intrinsicTorsionHom_comp_eq_mulByN G H f h n m hf
example (G H : CommGroupSchemeOver S)
    (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (h : H.overObj ⟶ G.overObj) [IsMonHom h]
    (p r k : ℕ)
    (hf : f ≫ h = G.mulByNOver (p ^ r)) (hh : h ≫ f = H.mulByNOver (p ^ r)) :
    intrinsicTorsionHom G H f (p ^ k) ≫ intrinsicTorsionHom H G h (p ^ k) =
        (G.torsion (p ^ k)).mulByN (p ^ r) ∧
      intrinsicTorsionHom H G h (p ^ k) ≫ intrinsicTorsionHom G H f (p ^ k) =
        (H.torsion (p ^ k)).mulByN (p ^ r) :=
  intrinsicTorsionHom_twoSided_primePower G H f h p r k hf hh
