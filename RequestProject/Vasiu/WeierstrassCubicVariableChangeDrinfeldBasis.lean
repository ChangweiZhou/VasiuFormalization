import RequestProject.Crystalline.DrinfeldCarrierGraphTransport
import RequestProject.Vasiu.WeierstrassCubicVariableChangeTorsion
import RequestProject.Vasiu.WeierstrassCubicVariableChangeBasisTuple

/-! # The actual Drinfeld basis condition is invariant under variable change

The original indexed graph product and multiplication-kernel ideal both
transport along the constructed carrier isomorphism. Their equality therefore
holds on one carrier exactly when it holds on the other, over any test scheme.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.WeierstrassCubic
open DrinfeldCarrierTransport

private theorem variableChange_prodKerGraph_congr {X S T : Scheme.{u}}
    (p : X ⟶ S) (t : T ⟶ S) {n : ℕ}
    (a b : Fin n → (T ⟶ X)) (ha : ∀ i, a i ≫ p = t)
    (hb : ∀ i, b i ≫ p = t) (h : a = b) :
    prodKerGraph p a ha = prodKerGraph p b hb := by
  subst b
  rfl

variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)

local notation "G" => projectiveCommGroupScheme W
local notation "Gv" => projectiveCommGroupScheme (v • W)

variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of A))

/-- The original carrier isomorphism after the arbitrary test base change. -/
abbrev projectiveVariableChangeTestMap : pullback (Gv).hom t ⟶ pullback (G).hom t :=
  carrierMap (Gv).hom (G).hom (projectiveVariableChangeIso W v)
    (projectiveVariableChange_over W v) t

theorem torsionIdealOver_comap_projectiveVariableChange (n : ℕ) :
    ((G).torsionIdealOver n t).comap (projectiveVariableChangeTestMap W v t) =
      (Gv).torsionIdealOver n t := by
  letI : IsSeparated (G).hom := by
    change IsSeparated (structureMorphism W)
    dsimp only [structureMorphism]
    infer_instance
  have hk : ((G).torsionIncl n).ker.comap (projectiveVariableChange W v) =
      ((Gv).torsionIncl n).ker :=
    ker_comap_of_isPullback (isPullback_projectiveVariableChangeTorsionIncl W v n)
  unfold CommGroupSchemeOver.torsionIdealOver
  rw [← Scheme.IdealSheafData.comap_comp, carrierMap_fst,
    Scheme.IdealSheafData.comap_comp]
  change (((G).torsionIncl n).ker.comap (projectiveVariableChange W v)).comap
    (pullback.fst (Gv).hom t) = _
  rw [hk]

theorem basisDivisorOver_comap_projectiveVariableChange (n : ℕ)
    (P Q : SchemeHomOver t (Gv).hom) :
    ((G).basisDivisorOver n t (variableChangeSection W v t P)
      (variableChangeSection W v t Q)).comap
        (projectiveVariableChangeTestMap W v t) = (Gv).basisDivisorOver n t P Q := by
  letI : IsSeparated (G).hom := by
    change IsSeparated (structureMorphism W)
    dsimp only [structureMorphism]
    infer_instance
  have htuple : (G).toAnthropicRelativeGroupLaw.basisTupleOver n t
      (variableChangeSection W v t P) (variableChangeSection W v t Q) =
      fun i => (Gv).toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i ≫
        projectiveVariableChange W v := by
    funext i
    exact (basisTupleOver_projectiveVariableChange W v t n P Q i).symm
  have hpost : ∀ i : Fin (n * n),
      ((Gv).toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i ≫
        projectiveVariableChange W v) ≫ (G).hom = t := by
    intro i
    change (_ ≫ projectiveVariableChange W v) ≫ structureMorphism W = t
    rw [Category.assoc, projectiveVariableChange_over]
    exact (Gv).toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q i
  change (prodKerGraph (G).hom _ _).comap _ = prodKerGraph (Gv).hom _ _
  rw [variableChange_prodKerGraph_congr (G).hom t _ _ _ hpost htuple]
  exact prodKerGraph_comap_carrierMap (Gv).hom (G).hom
    (projectiveVariableChangeIso W v) (projectiveVariableChange_over W v) t
    ((Gv).toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
    ((Gv).toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q)

/-- Every actual intrinsic basis, in both directions, on the original carriers. -/
theorem isDrinfeldBasisOver_projectiveVariableChange_iff (n : ℕ)
    (P Q : SchemeHomOver t (Gv).hom) :
    (Gv).IsDrinfeldBasisOver n t P Q ↔
      (G).IsDrinfeldBasisOver n t (variableChangeSection W v t P)
        (variableChangeSection W v t Q) := by
  rw [(Gv).isDrinfeldBasisOver_iff, (G).isDrinfeldBasisOver_iff]
  constructor
  · intro h
    apply comap_injective_of_isIso (projectiveVariableChangeTestMap W v t)
    change ((G).basisDivisorOver n t (variableChangeSection W v t P)
      (variableChangeSection W v t Q)).comap (projectiveVariableChangeTestMap W v t) =
      ((G).torsionIdealOver n t).comap (projectiveVariableChangeTestMap W v t)
    rw [basisDivisorOver_comap_projectiveVariableChange,
      torsionIdealOver_comap_projectiveVariableChange, h]
  · intro h
    have hc := congrArg
      (fun I => I.comap (projectiveVariableChangeTestMap W v t)) h
    simpa only [basisDivisorOver_comap_projectiveVariableChange,
      torsionIdealOver_comap_projectiveVariableChange] using hc

end VasiuICM.WeierstrassCubic
