import RequestProject.Reuse.RootsOfUnityAffineGeometry
import RequestProject.Reuse.RelativeAffineGlobalSectionsEquiv
import RequestProject.Crystalline.GroupSchemeOver
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! The actual roots-of-unity group scheme represented on all schemes over the base. -/
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM

/-- Roots of unity as a group-valued functor on rings. -/
def rootsUnityGroupFunctor (n : ℕ) : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj B := GrpCat.of (rootsOfUnity n B)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom n)
  map_id B := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply rootsOfUnity.coe_injective
    rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply rootsOfUnity.coe_injective
    rfl

/-- Global roots of unity on every test scheme over Spec R. -/
def rootsUnityOverFunctor (R : Type u) [CommRing R] (n : ℕ) :
    (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ GrpCat.{u} :=
  (Over.forget (Spec (CommRingCat.of R))).op ⋙ Scheme.Γ ⋙ rootsUnityGroupFunctor n

/-- Positive-order polynomial roots are canonically units. -/
def rootsUnityUnitEquiv (B : Type u) [CommRing B] (n : ℕ) [NeZero n] :
    {x : B // x ^ n = 1} ≃ rootsOfUnity n B where
  toFun x := rootsOfUnity.mkOfPowEq x.val x.property
  invFun x := ⟨x.val.val, (mem_rootsOfUnity' n x.val).mp x.property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply rootsOfUnity.coe_injective; rfl

/-- The representing equivalence uses the actual structural algebra action. -/
def rootsUnitySchemePointEquiv (R : Type u) [CommRing R] (n : ℕ) [NeZero n]
    (Y : Over (Spec (CommRingCat.of R))) :
    (Y ⟶ Over.mk (rootsUnityStructure R n)) ≃ rootsOfUnity n Γ(Y.left, ⊤) := by
  letI := relativeGammaAlgebra R Y.left Y.hom
  exact (relativeAffineAlgHomEquiv R (rootsUnityAlgebra R n) Y.left Y.hom).trans
    ((rootsUnityAlgebraHomEquiv R Γ(Y.left, ⊤) n).trans (rootsUnityUnitEquiv Γ(Y.left, ⊤) n))

/-- Naturality is induced by the actual map on global sections. -/
theorem rootsUnitySchemePointEquiv_naturality (R : Type u) [CommRing R]
    (n : ℕ) [NeZero n] {Y Z : Over (Spec (CommRingCat.of R))}
    (v : Z ⟶ Y) (g : Y ⟶ Over.mk (rootsUnityStructure R n)) :
    rootsUnitySchemePointEquiv R n Z (v ≫ g) =
      restrictRootsOfUnity v.left.appTop.hom n (rootsUnitySchemePointEquiv R n Y g) := by
  letI := relativeGammaAlgebra R Y.left Y.hom
  letI := relativeGammaAlgebra R Z.left Z.hom
  apply rootsOfUnity.coe_injective
  change relativeAffineAlgHomEquiv R (rootsUnityAlgebra R n) Z.left Z.hom (v ≫ g)
      (AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ n - 1)) = _
  have hn := relativeAffineAlgHomEquiv_naturality R (rootsUnityAlgebra R n)
    Y.left Z.left Y.hom Z.hom v.left (Over.w v) g
  exact congrArg (fun q => q (AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ n - 1))) hn

/-- Representability is proved on arbitrary schemes, not only affine test objects. -/
def rootsUnityRepresentableBy (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityOverFunctor R n ⋙ forget _).RepresentableBy (Over.mk (rootsUnityStructure R n)) where
  homEquiv {Y} := rootsUnitySchemePointEquiv R n Y
  homEquiv_comp {Y Z} v g := rootsUnitySchemePointEquiv_naturality R n v g

/-- Actual scheme group operations supplied by represented pointwise groups. -/
def rootsUnityGrpObj (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    GrpObj (Over.mk (rootsUnityStructure R n)) :=
  GrpObj.ofRepresentableBy _ (rootsUnityOverFunctor R n) (rootsUnityRepresentableBy R n)

/-- Pointwise multiplication is literal multiplication of global roots of unity. -/
theorem rootsUnitySchemePointEquiv_mul (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    ∀ (Y : Over (Spec (CommRingCat.of R))) (a b : Y ⟶ Over.mk (rootsUnityStructure R n)),
      rootsUnitySchemePointEquiv R n Y (a * b) =
        rootsUnitySchemePointEquiv R n Y a * rootsUnitySchemePointEquiv R n Y b := by
  letI := rootsUnityGrpObj R n
  intro Y a b
  exact ((yonedaGrpObjIsoOfRepresentableBy _ (rootsUnityOverFunctor R n)
    (rootsUnityRepresentableBy R n)).hom.app (op Y)).hom.map_mul a b

theorem rootsUnitySchemePointEquiv_one (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    ∀ (Y : Over (Spec (CommRingCat.of R))),
      rootsUnitySchemePointEquiv R n Y (1 : Y ⟶ Over.mk (rootsUnityStructure R n)) = 1 := by
  letI := rootsUnityGrpObj R n
  intro Y
  exact ((yonedaGrpObjIsoOfRepresentableBy _ (rootsUnityOverFunctor R n)
    (rootsUnityRepresentableBy R n)).hom.app (op Y)).hom.map_one

theorem rootsUnitySchemePointEquiv_inv (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    ∀ (Y : Over (Spec (CommRingCat.of R))) (a : Y ⟶ Over.mk (rootsUnityStructure R n)),
      rootsUnitySchemePointEquiv R n Y a⁻¹ = (rootsUnitySchemePointEquiv R n Y a)⁻¹ := by
  letI := rootsUnityGrpObj R n
  intro Y a
  exact map_inv ((yonedaGrpObjIsoOfRepresentableBy _ (rootsUnityOverFunctor R n)
    (rootsUnityRepresentableBy R n)).hom.app (op Y)).hom a

theorem rootsUnityIsCommMonObj (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    IsCommMonObj (Over.mk (rootsUnityStructure R n)) := by
  letI := rootsUnityGrpObj R n
  rw [isCommMonObj_iff_isMulCommutative]
  intro Y
  refine ⟨⟨fun a b => (rootsUnitySchemePointEquiv R n Y).injective ?_⟩⟩
  rw [rootsUnitySchemePointEquiv_mul, rootsUnitySchemePointEquiv_mul, mul_comm]

/-- The same finite flat affine scheme, now with actual commutative group operations. -/
def rootsUnityCommGroupScheme (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    CommGroupSchemeOver (Spec (CommRingCat.of R)) :=
  letI := rootsUnityGrpObj R n
  haveI := rootsUnityIsCommMonObj R n
  CommGroupSchemeOver.ofOverComm (Over.mk (rootsUnityStructure R n))

@[simp] theorem rootsUnityCommGroupScheme_carrier (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).carrier = Spec (CommRingCat.of (rootsUnityAlgebra R n)) := rfl

@[simp] theorem rootsUnityCommGroupScheme_hom (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).hom = rootsUnityStructure R n := rfl

theorem rootsUnityCommGroupScheme_finite_flat_lfp (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    IsFinite (rootsUnityCommGroupScheme R n).hom ∧ Flat (rootsUnityCommGroupScheme R n).hom ∧
      LocallyOfFinitePresentation (rootsUnityCommGroupScheme R n).hom :=
  (rootsUnityStructure_finite_flat_lfp R n (NeZero.ne n)).2.2
end VasiuICM
