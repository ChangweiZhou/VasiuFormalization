import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldPoints
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Crystalline.IntrinsicDrinfeldLevelForget

/-! # The actual level-forgetting maps commute with variable change

The equivalence transports the two original sections, and the existing
forgetting operation scales exactly those sections. Relative dimension is
proved for the actual projective carriers. The final endpoint supplies the
torsion instances from invertibility of the two levels.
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

local instance variableChangeLowering_separated (U : WeierstrassCurve A) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance variableChangeLowering_relativeDimension
    (U : WeierstrassCurve A) [U.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

/-- Section postcomposition commutes with the actual represented lowering map. -/
theorem variableChangeDrinfeldPointsEquiv_lower {m n : ℕ}
    [Etale ((G).torsion m).hom] [Etale ((G).torsion n).hom]
    [Etale ((Gv).torsion m).hom] [Etale ((Gv).torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
    {B : Type u} [CommRing B] [Algebra A B] (x : (Gv).DrinfeldPoints n B) :
    variableChangeDrinfeldPointsEquiv W v m B ((Gv).drinfeldPointLower hm hn hmn x) =
      (G).drinfeldPointLower hm hn hmn (variableChangeDrinfeldPointsEquiv W v n B x) := by
  apply (G).drinfeldPoint_ext m
  · exact congrArg
      (fun P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap A B))) (G).hom => P.1)
      (variableChangeSection_nsmul W v _ (n / m) x.1.1)
  · exact congrArg
      (fun Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap A B))) (G).hom => Q.1)
      (variableChangeSection_nsmul W v _ (n / m) x.1.2)

/-- For invertible levels, all geometric instances in the comparison are supplied. -/
theorem variableChangeDrinfeldPointsEquiv_lower_of_isUnit {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
    (hum : IsUnit (m : A)) (hun : IsUnit (n : A))
    {B : Type u} [CommRing B] [Algebra A B] (x : (Gv).DrinfeldPoints n B) :
    letI : Etale ((G).torsion m).hom := projectiveCommGroupScheme_torsion_etale W m hum
    letI : Etale ((G).torsion n).hom := projectiveCommGroupScheme_torsion_etale W n hun
    letI : Etale ((Gv).torsion m).hom :=
      projectiveCommGroupScheme_torsion_etale (v • W) m hum
    letI : Etale ((Gv).torsion n).hom :=
      projectiveCommGroupScheme_torsion_etale (v • W) n hun
    variableChangeDrinfeldPointsEquiv W v m B ((Gv).drinfeldPointLower hm hn hmn x) =
      (G).drinfeldPointLower hm hn hmn (variableChangeDrinfeldPointsEquiv W v n B x) := by
  letI : Etale ((G).torsion m).hom := projectiveCommGroupScheme_torsion_etale W m hum
  letI : Etale ((G).torsion n).hom := projectiveCommGroupScheme_torsion_etale W n hun
  letI : Etale ((Gv).torsion m).hom :=
    projectiveCommGroupScheme_torsion_etale (v • W) m hum
  letI : Etale ((Gv).torsion n).hom :=
    projectiveCommGroupScheme_torsion_etale (v • W) n hun
  exact variableChangeDrinfeldPointsEquiv_lower W v hm hn hmn x

end VasiuICM.WeierstrassCubic
