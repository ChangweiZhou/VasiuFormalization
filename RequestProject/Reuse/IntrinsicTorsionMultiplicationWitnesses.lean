import RequestProject.Reuse.IntrinsicTorsionMorphism

/-! Actual multiplication witnesses restrict to the original torsion group schemes. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}}

/-- Restricting ambient multiplication gives multiplication on the actual torsion group. -/
theorem intrinsicTorsionHom_mulByN (G : CommGroupSchemeOver S) (n m : ℕ) :
    intrinsicTorsionHom G G (G.mulByNOver m) n = (G.torsion n).mulByN m := by
  apply (cancel_mono (G.torsionIncl n)).1
  rw [intrinsicTorsionHom_incl, G.torsion_mulByN_comp_torsionIncl]
  rfl

/-- An actual bounded composite identity restricts without a supplied stage identity. -/
theorem intrinsicTorsionHom_comp_eq_mulByN
    (G H : CommGroupSchemeOver S)
    (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (h : H.overObj ⟶ G.overObj) [IsMonHom h]
    (n m : ℕ) (hf : f ≫ h = G.mulByNOver m) :
    intrinsicTorsionHom G H f n ≫ intrinsicTorsionHom H G h n =
      (G.torsion n).mulByN m := by
  have hleft : f.left ≫ h.left = G.mulByN m := congrArg (fun q => q.left) hf
  apply (cancel_mono (G.torsionIncl n)).1
  calc
    (intrinsicTorsionHom G H f n ≫ intrinsicTorsionHom H G h n) ≫ G.torsionIncl n =
        G.torsionIncl n ≫ (f.left ≫ h.left) := by
      simp only [Category.assoc, intrinsicTorsionHom_incl, intrinsicTorsionHom_incl_assoc]
    _ = G.torsionIncl n ≫ G.mulByN m := congrArg (fun q => G.torsionIncl n ≫ q) hleft
    _ = (G.torsion n).mulByN m ≫ G.torsionIncl n :=
      (G.torsion_mulByN_comp_torsionIncl n m).symm

/-- Both bounded inverse identities hold on the same original finite-level carriers. -/
theorem intrinsicTorsionHom_twoSided_primePower
    (G H : CommGroupSchemeOver S)
    (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (h : H.overObj ⟶ G.overObj) [IsMonHom h]
    (p r k : ℕ)
    (hf : f ≫ h = G.mulByNOver (p ^ r))
    (hh : h ≫ f = H.mulByNOver (p ^ r)) :
    intrinsicTorsionHom G H f (p ^ k) ≫ intrinsicTorsionHom H G h (p ^ k) =
        (G.torsion (p ^ k)).mulByN (p ^ r) ∧
      intrinsicTorsionHom H G h (p ^ k) ≫ intrinsicTorsionHom G H f (p ^ k) =
        (H.torsion (p ^ k)).mulByN (p ^ r) := by
  exact ⟨intrinsicTorsionHom_comp_eq_mulByN G H f h (p ^ k) (p ^ r) hf,
    intrinsicTorsionHom_comp_eq_mulByN H G h f (p ^ k) (p ^ r) hh⟩
end VasiuICM.CommGroupSchemeOver
