import RequestProject.Vasiu.ProjectiveIdealLaurentQuotientSections

/-! The SAME original ideal sheaf and literal Laurent restriction induce
actual quotient-chart restriction maps, with exact section compatibility. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (R : Type u) [CommRing R]
variable {J K : Finset (Fin N)}

def partialLaurentWeightZeroRestriction (hJK : J ⊆ K) :
    partialLaurentWeightComponent N J R 0 →ₐ[R] partialLaurentWeightComponent N K R 0 where
  toFun p := ⟨partialLaurentCoordinateRestriction R hJK p.val,
    partialLaurentCoordinateRestriction_weight R hJK 0 p.val p.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)
  commutes' r := Subtype.ext ((partialLaurentCoordinateRestriction R hJK).commutes r)

theorem partialLaurentWeightZeroRestriction_sections (hJK : J ⊆ K)
    (hJ : J.Nonempty) (hK : K.Nonempty) :
    (partialLaurentWeightZeroRestriction R hJK).toRingHom.comp
      (polynomialProjectiveOverlapLaurentEquiv N J R hJ).toRingHom =
    (polynomialProjectiveOverlapLaurentEquiv N K R hK).toRingHom.comp
      (((Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
        (homOfLE (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_factor R hJK⟩)).op).hom) := by
  apply RingHom.ext
  intro s
  apply Subtype.ext
  exact (polynomialProjectiveOverlapLaurent_restriction R hJK hJ hK s).symm

variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdealLaurentOverlap_map (hJK : J ⊆ K)
    (hJ : J.Nonempty) (hK : K.Nonempty) :
    (projectiveIdealLaurentOverlap N J R I hJ).map (partialLaurentWeightZeroRestriction R hJK).toRingHom =
      projectiveIdealLaurentOverlap N K R I hK := by
  unfold projectiveIdealLaurentOverlap
  rw [Ideal.map_map,partialLaurentWeightZeroRestriction_sections R hJK hJ hK,← Ideal.map_map]
  exact congrArg (fun L => L.map (polynomialProjectiveOverlapLaurentEquiv N K R hK).toRingHom)
    (I.map_ideal (show projectiveLaurentAffineOpen N R K hK ≤ projectiveLaurentAffineOpen N R J hJ from
      Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_factor R hJK⟩))

def projectiveIdealLaurentQuotientRestriction (hJK : J ⊆ K)
    (hJ : J.Nonempty) (hK : K.Nonempty) :
    ProjectiveIdealLaurentQuotient N R I J hJ →ₐ[R] ProjectiveIdealLaurentQuotient N R I K hK :=
  Ideal.quotientMapₐ _ (partialLaurentWeightZeroRestriction R hJK)
    (Ideal.map_le_iff_le_comap.mp (projectiveIdealLaurentOverlap_map R I hJK hJ hK).le)

theorem projectiveIdealLaurentQuotientRestriction_sections (hJK : J ⊆ K)
    (hJ : J.Nonempty) (hK : K.Nonempty)
    (s : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)) :
    projectiveIdealLaurentQuotientSectionsEquiv N R I K hK
      (I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono
        (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_factor R hJK⟩))).op s) =
      projectiveIdealLaurentQuotientRestriction R I hJK hJ hK
        (projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ s) := by
  obtain ⟨a,rfl⟩ := I.subschemeι_app_surjective (projectiveLaurentAffineOpen N R J hJ) s
  have hn := I.subschemeι.naturality
    (homOfLE (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_factor R hJK⟩)).op
  have hm : (TopologicalSpace.Opens.map I.subschemeι.base).map
      (homOfLE (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_factor R hJK⟩)) =
      homOfLE (I.subschemeι.preimage_mono
        (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_factor R hJK⟩)) := Subsingleton.elim _ _
  simp only [Quiver.Hom.unop_op,hm] at hn
  have ha := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hn) a
  simp only [CommRingCat.hom_comp,RingHom.comp_apply] at ha
  rw [← ha]
  change (projectiveIdealLaurentQuotientSectionsEquiv N R I K hK).toRingHom
      ((I.subschemeι.app (projectiveLaurentAffineOpen N R K hK).1).hom _) =
    projectiveIdealLaurentQuotientRestriction R I hJK hJ hK
      ((projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ).toRingHom
        ((I.subschemeι.app (projectiveLaurentAffineOpen N R J hJ).1).hom a))
  rw [projectiveIdealLaurentQuotientSectionsEquiv_app,
    projectiveIdealLaurentQuotientSectionsEquiv_app]
  change Ideal.Quotient.mk _ (polynomialProjectiveOverlapLaurentEquiv N K R hK _) =
    Ideal.Quotient.mk _ (partialLaurentWeightZeroRestriction R hJK
      (polynomialProjectiveOverlapLaurentEquiv N J R hJ a))
  congr 1
  exact (RingHom.congr_fun (partialLaurentWeightZeroRestriction_sections R hJK hJ hK) a).symm

end VasiuICM
#print axioms VasiuICM.projectiveIdealLaurentOverlap_map
#print axioms VasiuICM.projectiveIdealLaurentQuotientRestriction_sections
