import RequestProject.Vasiu.ActualCechH0Kernel
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.ActualCech
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (U V : X.Opens)

def boolOpenCover : Bool → X.Opens := fun b => if b then V else U

def pairDifferential : baseSections p M U × baseSections p M V →ₗ[Γ(S,⊤)]
    baseSections p M (U ⊓ V) :=
  (restrict p M (show U ⊓ V ≤ U from inf_le_left)).comp (LinearMap.fst _ _ _) -
  (restrict p M (show U ⊓ V ≤ V from inf_le_right)).comp (LinearMap.snd _ _ _)

/-- The actual four-entry Bool Cech kernel is the two-section matching kernel. -/
def boolKernelPairEquiv :
    LinearMap.ker (differential p M (boolOpenCover U V)) ≃ₗ[Γ(S,⊤)]
      LinearMap.ker (pairDifferential p M U V) where
  toFun c := ⟨(c.val false,c.val true), by
    have h := congrFun c.property (false,true)
    exact h⟩
  invFun z := ⟨(fun b => by cases b; exact z.val.1; exact z.val.2), by
    funext ij
    rcases ij with ⟨i,j⟩
    cases i <;> cases j
    · exact sub_self _
    · exact z.property
    · apply sub_eq_zero.mpr
      have hz : M.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op z.val.1 =
          M.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op z.val.2 :=
        sub_eq_zero.mp z.property
      have h := congrArg (M.presheaf.map
        (homOfLE (show V ⊓ U ≤ U ⊓ V from le_inf inf_le_right inf_le_left)).op) hz
      simpa only [ModuleLocalGlue.res_comp] using! h.symm
    · exact sub_self _⟩
  left_inv c := by
    apply Subtype.ext
    funext b
    cases b <;> rfl
  right_inv z := by
    apply Subtype.ext
    rfl
  map_add' a b := by apply Subtype.ext; rfl
  map_smul' a b := by apply Subtype.ext; rfl

def globalSectionsPairEquiv (hcover : U ⊔ V = ⊤) :
    baseSections p M ⊤ ≃ₗ[Γ(S,⊤)] LinearMap.ker (pairDifferential p M U V) :=
  (globalSectionsKernelEquiv p M (boolOpenCover U V)
    (by simpa only [boolOpenCover, iSup_bool_eq, Bool.false_eq_true, if_false, if_true, sup_comm]
      using hcover)).trans (boolKernelPairEquiv p M U V)

@[simp] theorem globalSectionsPairEquiv_fst (hcover : U ⊔ V = ⊤)
    (s : baseSections p M ⊤) :
    (globalSectionsPairEquiv p M U V hcover s).val.1 =
      M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s := rfl
@[simp] theorem globalSectionsPairEquiv_snd (hcover : U ⊔ V = ⊤)
    (s : baseSections p M ⊤) :
    (globalSectionsPairEquiv p M U V hcover s).val.2 =
      M.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s := rfl
end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.boolKernelPairEquiv
#print axioms VasiuICM.ActualCech.globalSectionsPairEquiv
#print axioms VasiuICM.ActualCech.globalSectionsPairEquiv_fst
#print axioms VasiuICM.ActualCech.globalSectionsPairEquiv_snd
