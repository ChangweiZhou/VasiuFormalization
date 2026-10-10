import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldLowering
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleLevel

/-! # Compatible actual bases transported with their prescribed lower marking

The lower basis is retained and its image is the literal postcomposition of
its ordered sections. Restricting the proved natural point equivalence gives
an equivalence of the existing compatible-point types, with scalar extension.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory NeronModelInfra

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)


local instance variableChangeCompatible_separated (U : WeierstrassCurve A)
    [U.IsElliptic] : IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance variableChangeCompatible_relativeDimension (U : WeierstrassCurve A)
    [U.IsElliptic] : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

variable {m n : ℕ}
variable [Etale ((projectiveCommGroupScheme W).torsion m).hom] [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme (v • W)).torsion m).hom] [Etale ((projectiveCommGroupScheme (v • W)).torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
variable (b : (projectiveCommGroupScheme (v • W)).DrinfeldPoints (R := A) m A)

set_option diagnostics true in
/-- The prescribed reduction equation is transported by the actual point map. -/
theorem variableChangeCompatibleDrinfeldPoints_condition_iff
    {B : Type u} [CommRing B] [Algebra A B] (x : (projectiveCommGroupScheme (v • W)).DrinfeldPoints (R := A) n B) :
    (projectiveCommGroupScheme (v • W)).drinfeldPointLower (R := A) hm hn hmn x =
        (projectiveCommGroupScheme (v • W)).drinfeldPointMap (R := A) (T := A) (T' := B) m (Algebra.ofId A B) b ↔
      (projectiveCommGroupScheme W).drinfeldPointLower (R := A) hm hn hmn (variableChangeDrinfeldPointsEquiv (A := A) W v n B x) =
        (projectiveCommGroupScheme W).drinfeldPointMap (R := A) (T := A) (T' := B) m (Algebra.ofId A B)
          (variableChangeDrinfeldPointsEquiv (A := A) W v m A b) := by
  rw [← variableChangeDrinfeldPointsEquiv_lower (A := A) W v hm hn hmn x,
    ← variableChangeDrinfeldPointsEquiv_map (A := A) W v m (Algebra.ofId A B) b]
  exact (variableChangeDrinfeldPointsEquiv (A := A) W v m B).injective.eq_iff.symm

/-- Actual compatible upper bases correspond with the fixed lower marking retained. -/
def variableChangeCompatibleDrinfeldPointsEquiv (B : Type u)
    [CommRing B] [Algebra A B] :
    (projectiveCommGroupScheme (v • W)).CompatibleDrinfeldPoints (R := A) hm hn hmn b B ≃
      (projectiveCommGroupScheme W).CompatibleDrinfeldPoints (R := A) hm hn hmn
        (variableChangeDrinfeldPointsEquiv (A := A) W v m A b) B :=
  (variableChangeDrinfeldPointsEquiv (A := A) W v n B).subtypeEquiv
    (fun x => variableChangeCompatibleDrinfeldPoints_condition_iff W v hm hn hmn b x)

@[simp] theorem variableChangeCompatibleDrinfeldPointsEquiv_val
    {B : Type u} [CommRing B] [Algebra A B]
    (x : (projectiveCommGroupScheme (v • W)).CompatibleDrinfeldPoints (R := A) hm hn hmn b B) :
    (variableChangeCompatibleDrinfeldPointsEquiv W v hm hn hmn b B x).1 =
      variableChangeDrinfeldPointsEquiv (A := A) W v n B x.1 := rfl

/-- The actual compatible-point equivalence is natural under scalar extension. -/
theorem variableChangeCompatibleDrinfeldPointsEquiv_map
    {B C : Type u} [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (φ : B →ₐ[A] C) (x : (projectiveCommGroupScheme (v • W)).CompatibleDrinfeldPoints (R := A) hm hn hmn b B) :
    variableChangeCompatibleDrinfeldPointsEquiv W v hm hn hmn b C
        ((projectiveCommGroupScheme (v • W)).compatibleDrinfeldPointMap (R := A) hm hn hmn b φ x) =
      (projectiveCommGroupScheme W).compatibleDrinfeldPointMap (R := A) hm hn hmn
        (variableChangeDrinfeldPointsEquiv (A := A) W v m A b) φ
        (variableChangeCompatibleDrinfeldPointsEquiv W v hm hn hmn b B x) := by
  apply Subtype.ext
  exact variableChangeDrinfeldPointsEquiv_map (A := A) W v n φ x.1

end VasiuICM.WeierstrassCubic
