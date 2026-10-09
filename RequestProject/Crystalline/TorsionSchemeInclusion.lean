import RequestProject.Crystalline.TorsionScheme

/-! # Multiplicativity of the intrinsic torsion inclusion

This is the existing kernel-representability multiplication theorem applied
to the actual pullback torsion scheme.
-/
noncomputable section
namespace VasiuICM.CommGroupSchemeOver
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {S : Scheme.{u}} (G : CommGroupSchemeOver S) (n : ℕ)

theorem torsionIncl_pair_mul {T : Scheme.{u}} (t : T ⟶ S)
    (a b : T ⟶ (G.torsion n).carrier)
    (ha : a ≫ (G.torsion n).hom = t) (hb : b ≫ (G.torsion n).hom = t) :
    pullback.lift a b (ha.trans hb.symm) ≫ (G.torsion n).mul ≫ G.torsionIncl n =
      pullback.lift (a ≫ G.torsionIncl n) (b ≫ G.torsionIncl n)
        (by
          rw [Category.assoc, Category.assoc, torsionIncl_comp_hom]
          exact ha.trans hb.symm) ≫ G.mul := by
  letI := G.torsionGrpObj n
  let aO : Over.mk t ⟶ G.torsionOver n := Over.homMk a ha
  let bO : Over.mk t ⟶ G.torsionOver n := Over.homMk b hb
  have h := kernel_homEquiv_mul (G.torsionOver n) (G.mulByNOver n)
    (G.torsionRepresentableBy n) aO bO
  exact congrArg (fun z : kerSubgroup (G.mulByNOver n) (Over.mk t) => z.val.left) h

end VasiuICM.CommGroupSchemeOver
