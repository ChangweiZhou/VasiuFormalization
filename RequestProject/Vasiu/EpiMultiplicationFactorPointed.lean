import RequestProject.Crystalline.IntrinsicTorsionDivisibility

/-! A factor of multiplication through an epimorphic group map is over the
original base and preserves its actual identity section. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)

theorem epi_multiplication_factor_pointed (q : G.overObj ⟶ H.overObj)
    [IsMonHom q] [Epi q.left] (n : ℕ) (f : H.carrier ⟶ G.carrier)
    (hf : q.left ≫ f = G.mulByN n) :
    f ≫ G.hom = H.hom ∧ H.one ≫ f = G.one := by
  constructor
  · apply (cancel_epi q.left).1
    calc
      q.left ≫ (f ≫ G.hom) = G.mulByN n ≫ G.hom := by
        rw [← Category.assoc, hf]
      _ = G.hom := G.mulByN_comp_hom n
      _ = q.left ≫ H.hom := q.w.symm
  · have hq : G.one ≫ q.left = H.one :=
      congrArg (fun a => a.left) (IsMonHom.one_hom q)
    calc
      H.one ≫ f = (G.one ≫ q.left) ≫ f := by rw [hq]
      _ = G.one ≫ G.mulByN n := by rw [Category.assoc, hf]
      _ = G.one := G.one_comp_mulByN n

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.epi_multiplication_factor_pointed
