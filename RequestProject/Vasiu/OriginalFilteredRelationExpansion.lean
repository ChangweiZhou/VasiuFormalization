import RequestProject.Vasiu.OriginalMonomialBasisExtension
import RequestProject.Vasiu.OriginalCompatibleLowPoleBases
import Mathlib.Algebra.BigOperators.Fin

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Module
open scoped BigOperators
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityDivisorBaseOrderMap_apply_trans {l m n : ℕ}
    (h : l ≤ m) (h' : m ≤ n)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule l),⊤)) :
    A.identityDivisorBaseOrderMap h' (A.identityDivisorBaseOrderMap h s) =
      A.identityDivisorBaseOrderMap (h.trans h') s := by
  exact congrArg (fun φ : A.identityDivisorModule l ⟶ A.identityDivisorModule n =>
    Hom.app φ (A.hom ⁻¹ᵁ ⊤) s) (A.identityDivisorOrderMap_trans h h')

/-- Expand the actual lower-pole preimage in the prescribed monomial basis.
This is a filtered degree-six relation, not a projective model assertion. -/
theorem identityDivisor_orderFive_image_expansion
    {ι : Type v} [Fintype ι]
    (b3 : Basis ι Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (b4 : Basis (ι ⊕ Fin 1) Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule 4),⊤))
    (b5 : Basis ((ι ⊕ Fin 1) ⊕ Fin 1) Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 5),⊤))
    (xx : Γ((pushforward A.hom).obj (A.identityDivisorModule 4),⊤))
    (xy : Γ((pushforward A.hom).obj (A.identityDivisorModule 5),⊤))
    (hb4 : ∀ j, b4 (Sum.inl j) = A.identityDivisorBaseOrderMap (show 3 ≤ 4 by omega) (b3 j))
    (hb4xx : b4 (Sum.inr 0) = xx)
    (hb5 : ∀ j, b5 (Sum.inl j) = A.identityDivisorBaseOrderMap (show 4 ≤ 5 by omega) (b4 j))
    (hb5xy : b5 (Sum.inr 0) = xy)
    (z : Γ((pushforward A.hom).obj (A.identityDivisorModule 5),⊤)) :
    ∃ (a : ι → Γ(S,⊤)) (a2 a1 : Γ(S,⊤)),
      A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega) z =
        ((∑ j, a j • A.identityDivisorBaseOrderMap (show 3 ≤ 6 by omega) (b3 j)) +
          a2 • A.identityDivisorBaseOrderMap (show 4 ≤ 6 by omega) xx) +
            a1 • A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega) xy := by
  refine ⟨(fun j => b5.repr z (Sum.inl (Sum.inl j))),
    b5.repr z (Sum.inl (Sum.inr 0)), b5.repr z (Sum.inr 0),?_⟩
  have h := congrArg (A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega)) (b5.sum_repr z)
  symm
  simpa only [Fintype.sum_sum_type,Fin.sum_univ_one,hb5,hb4,hb4xx,hb5xy,
    map_add,map_sum,_root_.map_smul,A.identityDivisorBaseOrderMap_apply_trans] using h

/-- Literal 1,x,y readback specializes the expansion to the five usual
filtered monomials. The coefficients belong to the actual native base ring. -/
theorem identityDivisor_orderFive_image_expansion_one_x_y
    (b3 : Basis ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (xx : Γ((pushforward A.hom).obj (A.identityDivisorModule 4),⊤))
    (xy : Γ((pushforward A.hom).obj (A.identityDivisorModule 5),⊤))
    (hb31 : b3 (Sum.inl (Sum.inl 0)) = A.identityDivisorBaseConstants 3 ⊤ 1)
    (hb3x : b3 (Sum.inl (Sum.inr 0)) = A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega) x)
    (hb3y : b3 (Sum.inr 0) = y)
    (z6 : Γ((pushforward A.hom).obj (A.identityDivisorModule 6),⊤))
    (hexp : ∃ (a : ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) → Γ(S,⊤)) (a2 a1 : Γ(S,⊤)),
      z6 = ((∑ j, a j • A.identityDivisorBaseOrderMap (show 3 ≤ 6 by omega) (b3 j)) +
        a2 • A.identityDivisorBaseOrderMap (show 4 ≤ 6 by omega) xx) +
          a1 • A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega) xy) :
    ∃ a6 a4 a3 a2 a1 : Γ(S,⊤),
      z6 = (((a6 • A.identityDivisorBaseConstants 6 ⊤ 1 +
        a4 • A.identityDivisorBaseOrderMap (show 2 ≤ 6 by omega) x) +
        a3 • A.identityDivisorBaseOrderMap (show 3 ≤ 6 by omega) y) +
        a2 • A.identityDivisorBaseOrderMap (show 4 ≤ 6 by omega) xx) +
        a1 • A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega) xy := by
  obtain ⟨a,a2,a1,ha⟩ := hexp
  refine ⟨a (Sum.inl (Sum.inl 0)),a (Sum.inl (Sum.inr 0)),a (Sum.inr 0),a2,a1,?_⟩
  have hc : A.identityDivisorBaseOrderMap (show 3 ≤ 6 by omega)
      (A.identityDivisorBaseConstants 3 ⊤ 1) = A.identityDivisorBaseConstants 6 ⊤ 1 :=
    LinearMap.congr_fun (A.identityDivisorBaseOrderMap_comp_constants
      (show 3 ≤ 6 by omega)) 1
  simpa only [Fintype.sum_sum_type,Fin.sum_univ_one,hb31,hb3x,hb3y,
    A.identityDivisorBaseOrderMap_apply_trans,hc] using ha

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderFive_image_expansion_one_x_y
