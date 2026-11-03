import RequestProject.Reuse.IdealNormalKernelCoordinates

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I K : Ideal A) (hKI : K ≤ I)
  (l t l' t' : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "P'" => ((l' → A) × (t' → A))
local notation "KP'" => ((l' → K) × (t' → K))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q'" => LinearMap.range (idealNormalInclusion A I l' t')

def idealNormalKernelVectorLinear : KP' →ₗ[A] P' where
  toFun := idealNormalKernelVector A K l' t'
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def idealNormalKernelVectorToNormal : KP' →ₗ[A] Q' where
  toFun := idealNormalKernelSubmoduleVector A I K hKI l' t'
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

def idealNormalKernelColumns (x : l ⊕ t → KP') : P →ₗ[A] KP' :=
  ((Pi.basisFun A l).prod (Pi.basisFun A t)).constr A x

def idealNormalKernelColumnMap (x : l ⊕ t → KP') : P →ₗ[A] P' :=
  (idealNormalKernelVectorLinear A K l' t').comp (idealNormalKernelColumns A K l t l' t' x)

theorem idealNormalKernelColumnMap_apply (x : l ⊕ t → KP') (v : P) :
    idealNormalKernelColumnMap A K l t l' t' x v =
      idealNormalKernelVector A K l' t' (idealNormalKernelColumns A K l t l' t' x v) := rfl

theorem idealNormalKernelColumns_basis (x : l ⊕ t → KP') (c : l ⊕ t) :
    idealNormalKernelColumns A K l t l' t' x
      (((Pi.basisFun A l).prod (Pi.basisFun A t)) c) = x c :=
  ((Pi.basisFun A l).prod (Pi.basisFun A t)).constr_basis A x c

theorem idealNormalKernelColumnMap_basis (x : l ⊕ t → KP') (c : l ⊕ t) :
    idealNormalKernelColumnMap A K l t l' t' x
      (((Pi.basisFun A l).prod (Pi.basisFun A t)) c) =
      idealNormalKernelVector A K l' t' (x c) := by
  rw [idealNormalKernelColumnMap_apply, idealNormalKernelColumns_basis]

/-- A restriction is produced: every ambient image already lies in the target normal submodule. -/
def idealNormalKernelColumnRestriction (x : l ⊕ t → KP') : Q →ₗ[A] Q' :=
  (idealNormalKernelVectorToNormal A I K hKI l' t').comp
    ((idealNormalKernelColumns A K l t l' t' x).comp
      (LinearMap.range (idealNormalInclusion A I l t)).subtype)

theorem idealNormalKernelColumnRestriction_coe (x : l ⊕ t → KP') (q : Q) :
    (idealNormalKernelColumnRestriction A I K hKI l t l' t' x q : P') =
      idealNormalKernelColumnMap A K l t l' t' x (q:P) := rfl

end VasiuICM
