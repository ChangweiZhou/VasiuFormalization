import RequestProject.Vasiu.ProjectiveIdealGlobalSectionsKernelOrderedPairs

/-! The ordered actual section zero-cocycles glue on the original closed
projective subscheme. This is native sheaf gluing, not a supplied comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
def projectiveSectionCompatible {X : Scheme.{u}} (U V : X.Opens)
    (s : Γ(X,U)) (t : Γ(X,V)) : Prop :=
  X.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op s =
    X.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op t

theorem projectiveSectionCompatible_symm {X : Scheme.{u}} {U V : X.Opens}
    {s : Γ(X,U)} {t : Γ(X,V)} (h : projectiveSectionCompatible U V s t) :
    projectiveSectionCompatible V U t s := by
  have hle : V ⊓ U ≤ U ⊓ V := (inf_comm V U).le
  have hh := congrArg (fun z => X.presheaf.map (homOfLE hle).op z) h
  change X.presheaf.map (homOfLE inf_le_left).op t =
    X.presheaf.map (homOfLE inf_le_right).op s
  simpa only [projectiveSectionCompatible,← CommRingCat.comp_apply,← Functor.map_comp] using! hh.symm

theorem projectiveSectionCompatible_of_restrict_eq {X : Scheme.{u}}
    {U V W : X.Opens} (hU : W ≤ U) (hV : W ≤ V) (hW : U ⊓ V ≤ W)
    {s : Γ(X,U)} {t : Γ(X,V)}
    (h : X.presheaf.map (homOfLE hU).op s = X.presheaf.map (homOfLE hV).op t) :
    projectiveSectionCompatible U V s t := by
  have hh := congrArg (fun z => X.presheaf.map (homOfLE hW).op z) h
  simpa only [projectiveSectionCompatible,← CommRingCat.comp_apply,← Functor.map_comp] using! hh

theorem projectiveSignedTwo_eq_zero {A : Type*} [AddCommGroup A] (a : Fin 2 → A)
    (h : (∑ j : Fin 2, (-1 : ℤ)^j.val • a j) = 0) : a 0 = a 1 := by
  rw [Fin.sum_univ_two] at h
  simpa only [Fin.val_zero,pow_zero,one_zsmul,Fin.val_one,pow_one,
    neg_one_zsmul,← sub_eq_add_neg,sub_eq_zero] using h

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdealOrderedOpen_two (S : OrderedLaurentIndex N 2) :
    projectiveIdealOrderedOpen N R I S =
      projectiveIdealOrderedOpen N R I (orderedLaurentFace S 0) ⊓
      projectiveIdealOrderedOpen N R I (orderedLaurentFace S 1) := by
  change I.subschemeι ⁻¹ᵁ polynomialProjectiveOrderedOpen N R S = _
  rw [polynomialProjectiveOrderedOpen_two]
  rfl

theorem projectiveIdealCechCocycle_face_compatible
    (s : ProjectiveIdealCechTerm N R I 0)
    (hs : projectiveIdealCechDifferential N R I s = 0)
    (S : OrderedLaurentIndex N 2) :
    projectiveSectionCompatible
      (projectiveIdealOrderedOpen N R I (orderedLaurentFace S 0))
      (projectiveIdealOrderedOpen N R I (orderedLaurentFace S 1))
      (s (orderedLaurentFace S 0)) (s (orderedLaurentFace S 1)) := by
  have hc := congrFun hs S
  change (∑ j : Fin 2, (-1 : ℤ)^j.val •
    (I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono
      (Proj.basicOpen_mono _ _ _
        ⟨_,partialLaurentDenominator_factor R (orderedLaurentCoordinateSet_face_subset S j)⟩))).op).hom
      (s (orderedLaurentFace S j))) = (0 : Γ(I.subscheme,projectiveIdealOrderedOpen N R I S)) at hc
  have he := projectiveSignedTwo_eq_zero _ hc
  exact projectiveSectionCompatible_of_restrict_eq _ _
    (le_of_eq (projectiveIdealOrderedOpen_two N R I S).symm) he

theorem projectiveIdealCechCocycle_compatible
    (s : ProjectiveIdealCechTerm N R I 0)
    (hs : projectiveIdealCechDifferential N R I s = 0) :
    TopCat.Presheaf.IsCompatible I.subscheme.presheaf
      (projectiveIdealOrderedOpen N R I (m := 1)) s := by
  intro S T
  change projectiveSectionCompatible (projectiveIdealOrderedOpen N R I S)
    (projectiveIdealOrderedOpen N R I T) (s S) (s T)
  rcases lt_trichotomy (orderedLaurentTuple N 1 S 0) (orderedLaurentTuple N 1 T 0) with h | h | h
  · have hh := projectiveIdealCechCocycle_face_compatible N R I s hs
      (orderedLaurent_pair S T h)
    rw [orderedLaurent_pair_face_zero,orderedLaurent_pair_face_one] at hh
    exact projectiveSectionCompatible_symm hh
  · have he : S = T := orderedLaurent_one_ext S T h
    subst T
    rfl
  · have hh := projectiveIdealCechCocycle_face_compatible N R I s hs
      (orderedLaurent_pair T S h)
    rw [orderedLaurent_pair_face_zero,orderedLaurent_pair_face_one] at hh
    exact hh

theorem projectiveIdealGlobalRestriction_surjective_cocycles
    (s : ProjectiveIdealCechTerm N R I 0)
    (hs : projectiveIdealCechDifferential N R I s = 0) :
    ∃ z : Γ(I.subscheme,⊤), projectiveIdealGlobalRestriction N R I z = s := by
  obtain ⟨z,hz,_⟩ := I.subscheme.sheaf.existsUnique_gluing'
    (projectiveIdealOrderedOpen N R I (m := 1)) ⊤
    (fun S => homOfLE le_top) (by rw [projectiveIdealOrderedOpen_cover])
    s (projectiveIdealCechCocycle_compatible N R I s hs)
  exact ⟨z,funext hz⟩

end VasiuICM
#print axioms VasiuICM.projectiveIdealCechCocycle_compatible
#print axioms VasiuICM.projectiveIdealGlobalRestriction_surjective_cocycles
