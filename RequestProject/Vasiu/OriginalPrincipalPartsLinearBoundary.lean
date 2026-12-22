import RequestProject.Vasiu.PrincipalPartsBoundaryZeroLift
import Mathlib.LinearAlgebra.Basis.Defs

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- A global PP basis gives an actual linear Cech boundary, with chosen
witness for every input and the exact original global-section kernel. The
basis need not be finite for this construction; the application uses Fin n. -/
theorem exists_principalParts_linear_boundary
    (n : ℕ) {ι : Type u} (U : ι → A.carrier.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : iSup U = ⊤)
    {κ : Type v}
    (b : Module.Basis κ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule n) ⊤)) :
    ∃ δ : baseSections A.hom (A.identityPrincipalPartsModule n) ⊤ →ₗ[Γ(S,⊤)]
        firstCokernel A.hom
          (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U,
      (∀ z, ∃ w : A.PrincipalPartsCechWitness n ⊤ U (fun _ => le_top) z,
        PrincipalPartsCechWitness.boundaryClass A w = δ z) ∧
      (∀ z, δ z = 0 ↔ ∃ s : Γ(A.identityDivisorModule n,⊤),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ s = z) ∧
      (firstCokernelDifferential A.hom
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U).comp δ = 0 := by
  classical
  let R := Γ(S,⊤)
  let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let L := A.identityDivisorModule n
  let P := A.identityPrincipalPartsModule n
  let inc := A.unitToIdentityDivisor n
  let π := A.identityPrincipalPartsProjection n
  let wb (k : κ) : A.PrincipalPartsCechWitness n ⊤ U (fun _ => le_top) (b k) :=
    Classical.choice (A.exists_principalPartsCechWitness n ⊤ U
      (fun _ => le_top) hU (b k))
  let t : baseSections A.hom P ⊤ →ₗ[R] C0 A.hom L U :=
    b.constr R (fun k i => (wb k).localLift i)
  let c : baseSections A.hom P ⊤ →ₗ[R] C1 A.hom O U :=
    b.constr R (fun k => PrincipalPartsCechWitness.cochain A (wb k))
  have ht_basis (k : κ) : t (b k) = (fun i => (wb k).localLift i) :=
    b.constr_basis R _ k
  have hc_basis (k : κ) : c (b k) = PrincipalPartsCechWitness.cochain A (wb k) :=
    b.constr_basis R _ k
  have hπt : (mapZero A.hom U π).comp t = restrictGlobal A.hom P U := by
    apply b.ext
    intro k
    change mapZero A.hom U π (t (b k)) = restrictGlobal A.hom P U (b k)
    rw [ht_basis]
    funext i
    exact (wb k).projection i
  have hinct : (mapOne A.hom U inc).comp c = (differential A.hom L U).comp t := by
    apply b.ext
    intro k
    change mapOne A.hom U inc (c (b k)) = differential A.hom L U (t (b k))
    rw [ht_basis,hc_basis]
    funext ij
    exact (wb k).difference ij.1 ij.2
  have hc : (differentialOne A.hom O U).comp c = 0 := by
    apply b.ext
    intro k
    change differentialOne A.hom O U (c (b k)) = 0
    rw [hc_basis]
    exact PrincipalPartsCechWitness.cochain_cycle A (wb k)
  let w (z : baseSections A.hom P ⊤) :
      A.PrincipalPartsCechWitness n ⊤ U (fun _ => le_top) z :=
    { localLift := t z
      overlap := fun i j => c z (i,j)
      projection := fun i => congrFun (LinearMap.congr_fun hπt z) i
      difference := fun i j => congrFun (LinearMap.congr_fun hinct z) (i,j)
      cocycle := (differentialOne_eq_zero_iff A.hom O U (c z)).mp
        (LinearMap.congr_fun hc z) }
  let δ := (LinearMap.range (differential A.hom O U)).mkQ.comp c
  refine ⟨δ,fun z => ⟨w z,rfl⟩,?_,?_⟩
  · intro z
    exact PrincipalPartsCechWitness.boundaryClass_eq_zero_iff A hcover (w z)
  · apply LinearMap.ext
    intro z
    exact PrincipalPartsCechWitness.cochain_cycle A (w z)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_principalParts_linear_boundary
