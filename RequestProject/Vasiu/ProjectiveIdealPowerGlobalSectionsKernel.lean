import RequestProject.Vasiu.ProjectiveIdealPowerKernelModel
import RequestProject.Vasiu.ProjectiveIdealKernelInverseNaturality
import RequestProject.Vasiu.AffineStructuralSectionMap

/-! Actual global sections of each coefficient thickening are the zero-kernel
of the SAME projective quotient complex of its produced kernel ideal.
Original R-scalars and literal tower restrictions are retained. This is not
an inverse-limit or completion comparison. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule

private theorem schemeIso_square_inv {X Y X' Y' : Scheme.{u}}
    (e : X ≅ X') (f : Y ≅ Y') (g : X ⟶ Y) (h : X' ⟶ Y')
    (hh : e.hom ≫ h = g ≫ f.hom) : e.inv ≫ g = h ≫ f.inv := by
  calc
    e.inv ≫ g = e.inv ≫ (g ≫ f.hom) ≫ f.inv := by simp
    _ = e.inv ≫ (e.hom ≫ h) ≫ f.inv := by rw [← hh]
    _ = h ≫ f.inv := by simp

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealPowerOriginalStructure (n : ℕ) :
    idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n ⟶ Spec (.of R) :=
  projectiveIdealPowerClosedMap N R I a n ≫ polynomialProjectiveStructure N R

@[reassoc] theorem projectiveIdealPowerOriginalStructure_readback (n : ℕ) :
    projectiveIdealPowerOriginalStructure N R I a n =
      pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n) ≫
          (I.subschemeι ≫ polynomialProjectiveStructure N R) := Category.assoc _ _ _

def projectiveIdealPowerImageSectionsAlgEquiv (n : ℕ) :
    letI := (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra ⊤
    letI := ((projectiveIdealPowerKernel N R I a n).subschemeι ≫
      polynomialProjectiveStructure N R).sectionsAlgebra ⊤
    Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤) ≃ₐ[R]
      Γ((projectiveIdealPowerKernel N R I a n).subscheme,⊤) := by
  let px := projectiveIdealPowerOriginalStructure N R I a n
  let pk := (projectiveIdealPowerKernel N R I a n).subschemeι ≫ polynomialProjectiveStructure N R
  let e := projectiveIdealPowerImageIso N R I a n
  letI := px.sectionsAlgebra ⊤
  letI := pk.sectionsAlgebra ⊤
  have hhom : e.hom ≫ pk = px := by
    change (projectiveIdealPowerImageIso N R I a n).hom ≫
      ((projectiveIdealPowerKernel N R I a n).subschemeι ≫ polynomialProjectiveStructure N R) = _
    rw [← Category.assoc,projectiveIdealPowerImageIso_hom_subschemeι]
    rfl
  have hinv : e.inv ≫ px = pk := by rw [← hhom,e.inv_hom_id_assoc]
  let f := affineStructuralSectionMap pk px e.inv hinv
  letI : IsIso e.inv.appTop := by
    change IsIso (Scheme.Γ.map e.inv.op)
    infer_instance
  exact AlgEquiv.ofBijective f (asIso e.inv.appTop).commRingCatIsoToRingEquiv.bijective

def projectiveIdealPowerGlobalSectionsKernelEquiv (n : ℕ) :
    letI := (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra ⊤
    Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤) ≃ₗ[R]
      LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R
        (projectiveIdealPowerKernel N R I a n) 0) := by
  letI := (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra ⊤
  letI := ((projectiveIdealPowerKernel N R I a n).subschemeι ≫
    polynomialProjectiveStructure N R).sectionsAlgebra ⊤
  exact (projectiveIdealPowerImageSectionsAlgEquiv N R I a n).toLinearEquiv.trans
    (projectiveIdealGlobalSectionsKernelEquiv N R (projectiveIdealPowerKernel N R I a n))

@[simp] theorem projectiveIdealPowerGlobalSectionsKernelEquiv_apply (n : ℕ)
    (z : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) :
    (projectiveIdealPowerGlobalSectionsKernelEquiv N R I a n z).val =
      projectiveIdealGlobalToQuotient N R (projectiveIdealPowerKernel N R I a n)
        ((projectiveIdealPowerImageIso N R I a n).inv.appTop.hom z) := rfl

theorem projectiveIdealPowerGlobalSectionsKernelEquiv_transition {m n : ℕ} (h : m ≤ n)
    (z : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) :
    projectiveIdealPowerGlobalSectionsKernelEquiv N R I a m
        ((idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom z) =
      projectiveIdealKernelInclusionMap N R (projectiveIdealPowerKernel_antitone N R I a h)
        (projectiveIdealPowerGlobalSectionsKernelEquiv N R I a n z) := by
  apply Subtype.ext
  change projectiveIdealGlobalToQuotient N R (projectiveIdealPowerKernel N R I a m)
      ((projectiveIdealPowerImageIso N R I a m).inv.appTop.hom
        ((idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom z)) =
    projectiveIdealQuotientCechInclusionMap N R (projectiveIdealPowerKernel_antitone N R I a h) 0
      (projectiveIdealGlobalToQuotient N R (projectiveIdealPowerKernel N R I a n)
        ((projectiveIdealPowerImageIso N R I a n).inv.appTop.hom z))
  rw [projectiveIdealGlobalToQuotient_inclusion]
  apply congrArg (projectiveIdealGlobalToQuotient N R (projectiveIdealPowerKernel N R I a m))
  have hh := schemeIso_square_inv
    (projectiveIdealPowerImageIso N R I a m) (projectiveIdealPowerImageIso N R I a n)
    (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h)
    (Scheme.IdealSheafData.inclusion (projectiveIdealPowerKernel_antitone N R I a h))
    (projectiveIdealPowerImageIso_transition_readback N R I a h)
  have ha := congrArg (fun f => f.appTop) hh
  try dsimp only at ha
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at ha
  exact ConcreteCategory.congr_hom ha z

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerGlobalSectionsKernelEquiv
#print axioms VasiuICM.projectiveIdealPowerGlobalSectionsKernelEquiv_transition
