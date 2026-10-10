import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldPoints
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Crystalline.IntrinsicDrinfeldLevelForget

/-! # Actual coefficient comparison commutes with finite-level lowering

Both operations act on the original ordered sections. Coefficient change
preserves their natural-number multiples, including after the test base map
is identified with the composite algebra map. -/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
universe u

private theorem nsmul_val_rebase {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R p)
    {s t : X ⟶ Spec (CommRingCat.of R)} (h : s = t) (k : ℕ)
    (P : SchemeHomOver s p) (Q : SchemeHomOver t p) (hPQ : P.1 = Q.1) :
    (G.nsmul s k P).1 = (G.nsmul t k Q).1 := by
  subst t
  have h' : P = Q := Subtype.ext hPQ
  subst Q
  rfl

variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B)

local instance coefficientLowering_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance coefficientLowering_dimension {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

theorem coefficientDrinfeldPointsEquiv_lower {m n : ℕ}
    [Etale ((projectiveCommGroupScheme W).torsion m).hom]
    [Etale ((projectiveCommGroupScheme W).torsion n).hom]
    [Etale ((projectiveCommGroupScheme (W.map f)).torsion m).hom]
    [Etale ((projectiveCommGroupScheme (W.map f)).torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
    {C : Type u} [CommRing C] [Algebra B C]
    (x : (projectiveCommGroupScheme (W.map f)).DrinfeldPoints (R := B) n C) :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    coefficientDrinfeldPointsEquiv W f m C
        ((projectiveCommGroupScheme (W.map f)).drinfeldPointLower hm hn hmn x) =
      (projectiveCommGroupScheme W).drinfeldPointLower hm hn hmn
        (coefficientDrinfeldPointsEquiv W f n C x) := by
  letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  have hbase : Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
      Spec.map (CommRingCat.ofHom f) =
        Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    rw [← Spec.map_comp]
    rfl
  have hmul
      (P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (projectiveCommGroupScheme (W.map f)).hom)
      (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap A C)))
        (projectiveCommGroupScheme W).hom)
      (hPQ : P.1 ≫ projectiveCoefficientMap W f = Q.1) :
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.nsmul
        _ (n / m) P).1 ≫ projectiveCoefficientMap W f =
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul
        _ (n / m) Q).1 := by
    have hc := congrArg
      (fun Z : SchemeHomOver
        (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ Spec.map (CommRingCat.ofHom f))
        (projectiveCommGroupScheme W).hom => Z.1)
      (coefficientSectionOver_nsmul W f _ (n / m) P)
    exact hc.trans (nsmul_val_rebase
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw hbase (n / m)
      (coefficientSectionOver W f _ P) Q hPQ)
  apply (projectiveCommGroupScheme W).drinfeldPoint_ext (R := A) m
  · exact hmul x.1.1 (coefficientDrinfeldPointsEquiv W f n C x).1.1
      (coefficientDrinfeldPointsEquiv_fst W f n x).symm
  · exact hmul x.1.2 (coefficientDrinfeldPointsEquiv W f n C x).1.2
      (coefficientDrinfeldPointsEquiv_snd W f n x).symm

end VasiuICM.WeierstrassCubic
