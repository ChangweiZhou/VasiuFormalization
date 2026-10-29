import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Surjectivity from lifts of ALL algebraically closed coefficient
specializations. Each base point is tested using the algebraic closure of
its ACTUAL residue field; a single nonempty geometric fibre is not enough. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {A : Type u} [CommRing A] {X : Scheme.{u}}

theorem surjective_of_algClosed_affineSpecializations
    (f : X ⟶ Spec (CommRingCat.of A))
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
      ∃ l : Spec (CommRingCat.of K) ⟶ X,
        l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A K))) : Surjective f := by
  constructor
  intro x
  let S := Spec (CommRingCat.of A)
  let k : Type u := S.residueField x
  letI : Field k := inferInstance
  let L := AlgebraicClosure k
  letI : Field L := inferInstance
  letI : IsAlgClosed L := inferInstance
  let ρ : A →+* k := (Spec.preimage (S.fromSpecResidueField x)).hom
  let φ : A →+* L := (algebraMap k L).comp ρ
  letI : Algebra A L := φ.toAlgebra
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap A L)) =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ S.fromSpecResidueField x := by
    change Spec.map ((Spec.preimage (S.fromSpecResidueField x)) ≫
      CommRingCat.ofHom (algebraMap k L)) = _
    rw [Spec.map_comp,Spec.map_preimage]
  obtain ⟨l,hl⟩ := h L
  refine ⟨l (IsLocalRing.closedPoint L),?_⟩
  change (l ≫ f) (IsLocalRing.closedPoint L) = x
  rw [hl,hspec]
  exact S.fromSpecResidueField_apply x _

/-- Relative geometric-point lifting implies topological surjectivity.
The coefficient structure is the one induced by the given point over the base. -/
theorem surjective_of_algClosed_relativeSpecializations
    {Y : Scheme.{u}} (f : X ⟶ Y) (t : Y ⟶ Spec (CommRingCat.of A))
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
      ∀ u : Spec (CommRingCat.of K) ⟶ Y,
        u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A K)) →
        ∃ v : Spec (CommRingCat.of K) ⟶ X, v ≫ f = u) : Surjective f := by
  constructor
  intro x
  let k : Type u := Y.residueField x
  letI : Field k := inferInstance
  let L := AlgebraicClosure k
  letI : Field L := inferInstance
  letI : IsAlgClosed L := inferInstance
  let u : Spec (CommRingCat.of L) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ Y.fromSpecResidueField x
  let ρ : A →+* L := (Spec.preimage (u ≫ t)).hom
  letI : Algebra A L := ρ.toAlgebra
  have hu : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
    change u ≫ t = Spec.map (Spec.preimage (u ≫ t))
    rw [Spec.map_preimage]
  obtain ⟨v,hv⟩ := h L u hu
  refine ⟨v (IsLocalRing.closedPoint L),?_⟩
  change (v ≫ f) (IsLocalRing.closedPoint L) = x
  rw [hv]
  exact Y.fromSpecResidueField_apply x _

end VasiuICM
#print axioms VasiuICM.surjective_of_algClosed_affineSpecializations

#print axioms VasiuICM.surjective_of_algClosed_relativeSpecializations
