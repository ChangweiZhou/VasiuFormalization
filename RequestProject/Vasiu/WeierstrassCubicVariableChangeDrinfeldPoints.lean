import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldBasis
import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum

/-! # Actual Drinfeld points transported by the constructed variable change

Both directions use the existing projective isomorphism. The exact intrinsic
basis theorem supplies the subtype proofs, and scalar extension commutes with
literal section postcomposition.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)

local notation "G" => projectiveCommGroupScheme W
local notation "Gv" => projectiveCommGroupScheme (v • W)

local instance variableChangePoints_separated (U : WeierstrassCurve A) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

/-- The inverse of the original projective change is also over the original base. -/
@[reassoc] theorem projectiveVariableChangeIso_inv_over :
    (projectiveVariableChangeIso W v).inv ≫ structureMorphism (v • W) =
      structureMorphism W := by
  rw [← projectiveVariableChange_over W v]
  change (projectiveVariableChangeIso W v).inv ≫
    (projectiveVariableChangeIso W v).hom ≫ structureMorphism W = _
  exact (projectiveVariableChangeIso W v).inv_hom_id_assoc _

/-- The actual section equivalence induced by the original projective isomorphism. -/
def variableChangeSectionEquiv {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of A)) :
    SchemeHomOver t (Gv).hom ≃ SchemeHomOver t (G).hom where
  toFun := variableChangeSection W v t
  invFun Q := ⟨Q.1 ≫ (projectiveVariableChangeIso W v).inv, by
    change (Q.1 ≫ (projectiveVariableChangeIso W v).inv) ≫
      structureMorphism (v • W) = t
    rw [Category.assoc, projectiveVariableChangeIso_inv_over]
    exact Q.2⟩
  left_inv P := by
    apply Subtype.ext
    change (P.1 ≫ (projectiveVariableChangeIso W v).hom) ≫
      (projectiveVariableChangeIso W v).inv = P.1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv Q := by
    apply Subtype.ext
    change (Q.1 ≫ (projectiveVariableChangeIso W v).inv) ≫
      (projectiveVariableChangeIso W v).hom = Q.1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp] theorem variableChangeSectionEquiv_apply {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of A)) (P : SchemeHomOver t (Gv).hom) :
    variableChangeSectionEquiv W v t P = variableChangeSection W v t P := rfl

/-- Genuine level-n points on the original carriers correspond in both directions. -/
def variableChangeDrinfeldPointsEquiv (n : ℕ) (B : Type u)
    [CommRing B] [Algebra A B] : (Gv).DrinfeldPoints n B ≃ (G).DrinfeldPoints n B :=
  let t := Spec.map (CommRingCat.ofHom (algebraMap A B))
  Equiv.subtypeEquiv
    ((variableChangeSectionEquiv W v t).prodCongr (variableChangeSectionEquiv W v t))
    (fun PQ => isDrinfeldBasisOver_projectiveVariableChange_iff W v t n PQ.1 PQ.2)

@[simp] theorem variableChangeDrinfeldPointsEquiv_fst (n : ℕ)
    {B : Type u} [CommRing B] [Algebra A B] (x : (Gv).DrinfeldPoints n B) :
    (variableChangeDrinfeldPointsEquiv W v n B x).1.1.1 =
      x.1.1.1 ≫ projectiveVariableChange W v := rfl

@[simp] theorem variableChangeDrinfeldPointsEquiv_snd (n : ℕ)
    {B : Type u} [CommRing B] [Algebra A B] (x : (Gv).DrinfeldPoints n B) :
    (variableChangeDrinfeldPointsEquiv W v n B x).1.2.1 =
      x.1.2.1 ≫ projectiveVariableChange W v := rfl

/-- The actual point equivalence is natural in the test algebra. -/
theorem variableChangeDrinfeldPointsEquiv_map (n : ℕ)
    {B C : Type u} [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (φ : B →ₐ[A] C) (x : (Gv).DrinfeldPoints n B) :
    variableChangeDrinfeldPointsEquiv W v n C ((Gv).drinfeldPointMap n φ x) =
      (G).drinfeldPointMap n φ (variableChangeDrinfeldPointsEquiv W v n B x) := by
  apply (G).drinfeldPoint_ext n
  · simp only [variableChangeDrinfeldPointsEquiv_fst,
      CommGroupSchemeOver.drinfeldPointMap_fst, Category.assoc]
  · simp only [variableChangeDrinfeldPointsEquiv_snd,
      CommGroupSchemeOver.drinfeldPointMap_snd, Category.assoc]

end VasiuICM.WeierstrassCubic
