import RequestProject.Vasiu.WeierstrassCubicVariableChangeMultiplication
import RequestProject.Crystalline.IntrinsicTorsionDivisibility

/-! # Actual torsion transport under the constructed variable change

The comparison is the map of the literal multiplication kernels induced by
the already proved origin and multiplication equations. All three maps of
the defining cospan are isomorphisms, hence so is the actual kernel map.
The comparison retains the inclusions, structure maps and divisibility maps.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)

local notation "G" => projectiveCommGroupScheme W
local notation "Gv" => projectiveCommGroupScheme (v • W)

/-- The actual map between the two original multiplication kernels. -/
def projectiveVariableChangeTorsionMap (n : ℕ) :
    (Gv).torsionCarrier n ⟶ (G).torsionCarrier n :=
  pullback.map ((Gv).mulByN n) (Gv).one ((G).mulByN n) (G).one
    (projectiveVariableChange W v) (𝟙 _) (projectiveVariableChange W v)
    (projectiveMulByN_variableChange W v n)
    (by
      change yOriginSection (v • W) ≫ projectiveVariableChange W v =
        (𝟙 _) ≫ yOriginSection W
      rw [Category.id_comp, projectiveVariableChange_origin_of_addition])

instance projectiveVariableChangeTorsionMap_isIso (n : ℕ) :
    IsIso (projectiveVariableChangeTorsionMap W v n) := by
  letI : IsIso (projectiveVariableChange W v) :=
    inferInstanceAs (IsIso (projectiveVariableChangeIso W v).hom)
  unfold projectiveVariableChangeTorsionMap
  exact pullback.map_isIso _ _ _ _ _ _ _ _ _

/-- The actual variable-change isomorphism on every intrinsic torsion scheme. -/
def projectiveVariableChangeTorsionIso (n : ℕ) :
    (Gv).torsionCarrier n ≅ (G).torsionCarrier n :=
  asIso (projectiveVariableChangeTorsionMap W v n)

@[reassoc] theorem projectiveVariableChangeTorsionIso_hom_incl (n : ℕ) :
    (projectiveVariableChangeTorsionIso W v n).hom ≫ (G).torsionIncl n =
      (Gv).torsionIncl n ≫ projectiveVariableChange W v := by
  simp only [projectiveVariableChangeTorsionIso, asIso_hom,
    projectiveVariableChangeTorsionMap, CommGroupSchemeOver.torsionIncl,
    pullback.map, pullback.lift_fst]

@[reassoc] theorem projectiveVariableChangeTorsionIso_hom_struct (n : ℕ) :
    (projectiveVariableChangeTorsionIso W v n).hom ≫ (G).torsionStruct n =
      (Gv).torsionStruct n := by
  simp only [projectiveVariableChangeTorsionIso, asIso_hom,
    projectiveVariableChangeTorsionMap, CommGroupSchemeOver.torsionStruct,
    pullback.map, pullback.lift_snd, Category.comp_id]

@[reassoc] theorem projectiveVariableChangeTorsionIso_hom_over (n : ℕ) :
    (projectiveVariableChangeTorsionIso W v n).hom ≫ ((G).torsion n).hom =
      ((Gv).torsion n).hom :=
  projectiveVariableChangeTorsionIso_hom_struct W v n

/-- The actual kernel inclusion square is cartesian. -/
theorem isPullback_projectiveVariableChangeTorsionIncl (n : ℕ) :
    IsPullback ((Gv).torsionIncl n)
      (projectiveVariableChangeTorsionIso W v n).hom
      (projectiveVariableChange W v) ((G).torsionIncl n) := by
  letI : IsIso (projectiveVariableChange W v) :=
    inferInstanceAs (IsIso (projectiveVariableChangeIso W v).hom)
  exact IsPullback.of_vert_isIso
    ⟨(projectiveVariableChangeTorsionIso_hom_incl W v n).symm⟩

/-- The same comparison commutes with the existing actual divisibility maps. -/
@[reassoc] theorem projectiveVariableChangeTorsionIso_inclusionOfDvd
    {m n : ℕ} (hmn : m ∣ n) :
    (Gv).torsionInclusionOfDvd hmn ≫
        (projectiveVariableChangeTorsionIso W v n).hom =
      (projectiveVariableChangeTorsionIso W v m).hom ≫
        (G).torsionInclusionOfDvd hmn := by
  apply pullback.hom_ext
  · change ((Gv).torsionInclusionOfDvd hmn ≫
        (projectiveVariableChangeTorsionIso W v n).hom) ≫ (G).torsionIncl n =
      ((projectiveVariableChangeTorsionIso W v m).hom ≫
        (G).torsionInclusionOfDvd hmn) ≫ (G).torsionIncl n
    simp only [Category.assoc, projectiveVariableChangeTorsionIso_hom_incl,
      CommGroupSchemeOver.torsionInclusionOfDvd_incl_assoc,
      CommGroupSchemeOver.torsionInclusionOfDvd_incl]
  · change ((Gv).torsionInclusionOfDvd hmn ≫
        (projectiveVariableChangeTorsionIso W v n).hom) ≫ ((G).torsion n).hom =
      ((projectiveVariableChangeTorsionIso W v m).hom ≫
        (G).torsionInclusionOfDvd hmn) ≫ ((G).torsion n).hom
    simp only [Category.assoc, projectiveVariableChangeTorsionIso_hom_over,
      CommGroupSchemeOver.torsionInclusionOfDvd_over]

end VasiuICM.WeierstrassCubic
