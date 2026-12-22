import RequestProject.Vasiu.IdentityDivisorModules
import RequestProject.Vasiu.ModuleFramePrincipalParts
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite affine, actually framed charts for the
original positive divisor over an arbitrary affine base. Affine intersections
and flat coefficient rings are produced. This does NOT assert that the rings
are finite over the base or that the Cech differential is surjective. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

/-- Separatedness of the original family makes its affine intersections affine. -/
theorem identityDivisor_affine_intersection (U V : A.carrier.affineOpens) :
    IsAffineOpen (U.1 ⊓ V.1) := by
  letI : IsAffine U.1.toScheme := U.2
  letI : IsAffineHom (U.1.ι ≫ A.hom) := inferInstance
  letI : IsAffineHom U.1.ι := IsAffineHom.of_comp U.1.ι A.hom
  have h := (V.2.preimage U.1.ι).image_of_isOpenImmersion U.1.ι
  simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] using h

/-- All actual affine-chart coefficient rings are flat over the base. -/
theorem identityDivisor_affine_structureMap_flat (U : A.carrier.affineOpens) :
    (A.hom.appLE ⊤ U.1 (by simp)).hom.Flat :=
  A.hom.flat_appLE (isAffineOpen_top S) U.2 (by simp)

variable [SmoothOfRelativeDimension 1 A.hom]

/-- Compactness selects finitely many produced divisor frames; no finite cover is supplied. -/
theorem exists_identityDivisor_finite_affine_framed_cover (n : ℕ) :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens)
      (η : ∀ i, Γ(A.identityDivisorModule n,(U i).1)),
      (⨆ i, (U i).1) = ⊤ ∧
      (∀ i, Scheme.Modules.IsFrameOn (η i) (U i).1) ∧
      (∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) ∧
      (∀ i, (A.hom.appLE ⊤ (U i).1 (by simp)).hom.Flat) := by
  classical
  letI : CompactSpace A.carrier := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hlocal (x : A.carrier) :
      ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
        ∃ η : Γ(A.identityDivisorModule n,U.1), Scheme.Modules.IsFrameOn η U.1 := by
    obtain ⟨U,hx,t,ht,hI,ξ,hξ,hinc,η,hη,hpair⟩ :=
      A.identity_divisor_module_localFrames n x
    exact ⟨U,hx,η,hη⟩
  choose U hx η hη using hlocal
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : A.carrier => ((U x).1 : Set A.carrier))
    (fun x => (U x).1.isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  refine ⟨s,fun i => U i,fun i => η i,?_,fun i => hη i,
    fun i j => A.identityDivisor_affine_intersection (U i) (U j),
    fun i => A.identityDivisor_affine_structureMap_flat (U i)⟩
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hxi⟩

/-- On an actually framed affine chart, divisor sections themselves are base-flat.
The scalar action is the literal original structure-map action. -/
theorem identityDivisor_framed_affine_sections_flat (n : ℕ)
    (U : A.carrier.affineOpens) (η : Γ(A.identityDivisorModule n,U.1))
    (hη : Scheme.Modules.IsFrameOn η U.1) :
    letI : Algebra Γ(S,⊤) Γ(A.carrier,U.1) :=
      (A.hom.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    letI : Module Γ(S,⊤) Γ(A.identityDivisorModule n,U.1) :=
      Module.compHom _ (algebraMap Γ(S,⊤) Γ(A.carrier,U.1))
    Module.Flat Γ(S,⊤) Γ(A.identityDivisorModule n,U.1) := by
  letI : Algebra Γ(S,⊤) Γ(A.carrier,U.1) :=
    (A.hom.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  letI : Module Γ(S,⊤) Γ(A.identityDivisorModule n,U.1) :=
    Module.compHom _ (algebraMap Γ(S,⊤) Γ(A.carrier,U.1))
  letI : IsScalarTower Γ(S,⊤) Γ(A.carrier,U.1)
      Γ(A.identityDivisorModule n,U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module.Flat Γ(S,⊤) Γ(A.carrier,U.1) :=
    A.identityDivisor_affine_structureMap_flat U
  exact Module.Flat.of_linearEquiv
    ((Scheme.Modules.frameSelfEquiv η hη).restrictScalars Γ(S,⊤)).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finite_affine_framed_cover
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_framed_affine_sections_flat

#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_affine_intersection
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_affine_structureMap_flat
