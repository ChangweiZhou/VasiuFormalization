import RequestProject.Vasiu.PrincipalPartsMVOffIdentityDifference
import RequestProject.Vasiu.ActualCechH1Exact
import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual local lifts and their unique original-unit differences. There is no
finite-generation assertion about the chart modules or derived H1. The
construction works for every affine family contained in W; a finite covering
family is a specialization, not an extra mathematical assumption. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ArithCoh.SheafCoh ArithCoh.Curves
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

structure PrincipalPartsCechWitness (n : ℕ) (W : A.carrier.Opens)
    {ι : Type u} (U : ι → A.carrier.Opens) (hUW : ∀ i, U i ≤ W)
    (z : Γ(A.identityPrincipalPartsModule n,W)) where
  localLift : ∀ i, Γ(A.identityDivisorModule n,U i)
  overlap : ∀ i j, Γ(A.carrier,U i ⊓ U j)
  projection : ∀ i,
    Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) (U i) (localLift i) =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE (hUW i)).op z
  difference : ∀ i j,
    Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U i ⊓ U j) (overlap i j) =
      (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op (localLift i) -
      (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_right).op (localLift j)
  cocycle : ∀ i j k,
    A.carrier.presheaf.map (homOfLE (triple_le₁₂ U i j k)).op (overlap i j) +
      A.carrier.presheaf.map (homOfLE (triple_le₂₃ U i j k)).op (overlap j k) =
    A.carrier.presheaf.map (homOfLE (triple_le₁₃ U i j k)).op (overlap i k)

theorem exists_principalPartsCechWitness (n : ℕ) (W : A.carrier.Opens)
    {ι : Type u} (U : ι → A.carrier.Opens) (hUW : ∀ i, U i ≤ W)
    (hU : ∀ i, IsAffineOpen (U i)) (z : Γ(A.identityPrincipalPartsModule n,W)) :
    Nonempty (A.PrincipalPartsCechWitness n W U hUW z) := by
  classical
  have hlift (i : ι) : ∃ w : Γ(A.identityDivisorModule n,U i),
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) (U i) w =
        (A.identityPrincipalPartsModule n).presheaf.map (homOfLE (hUW i)).op z :=
    A.identityPrincipalPartsProjection_affine_surjective n (hU i) _
  choose w hw using hlift
  have hdiff (i j : ι) : ∃ c : Γ(A.carrier,U i ⊓ U j),
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U i ⊓ U j) c =
        (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op (w i) -
        (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_right).op (w j) := by
    apply A.identityPrincipalPartsProjection_section_kernel n (U i ⊓ U j)
    rw [map_sub, moduleHom_app_restrict, moduleHom_app_restrict, hw i, hw j]
    simp only [moduleRestriction_comp, sub_self]
  choose c hc using hdiff
  refine ⟨⟨w,c,hw,hc,?_⟩⟩
  intro i j k
  apply A.unitToIdentityDivisor_app_injective n (U i ⊓ U j ⊓ U k)
  change Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) _
      (((Scheme.Modules.presheaf (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)).map
        (homOfLE (triple_le₁₂ U i j k)).op (c i j)) +
       ((Scheme.Modules.presheaf (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)).map
        (homOfLE (triple_le₂₃ U i j k)).op (c j k))) =
    Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) _
      ((Scheme.Modules.presheaf (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)).map
        (homOfLE (triple_le₁₃ U i j k)).op (c i k))
  rw [map_add, moduleHom_app_restrict, moduleHom_app_restrict,
    moduleHom_app_restrict, hc i j, hc j k, hc i k]
  simp only [map_sub,moduleRestriction_comp]
  abel

/-- Literal base-linear C1 coordinates of the witness (the definition itself
is not asserted linear in z, since affine lifts were chosen). -/
def PrincipalPartsCechWitness.cochain {n : ℕ} {W : A.carrier.Opens}
    {ι : Type u} {U : ι → A.carrier.Opens} {hUW : ∀ i, U i ≤ W}
    {z : Γ(A.identityPrincipalPartsModule n,W)}
    (w : A.PrincipalPartsCechWitness n W U hUW z) :
    ActualCech.C1 A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U :=
  fun ij => w.overlap ij.1 ij.2

theorem PrincipalPartsCechWitness.cochain_cycle {n : ℕ} {W : A.carrier.Opens}
    {ι : Type u} {U : ι → A.carrier.Opens} {hUW : ∀ i, U i ≤ W}
    {z : Γ(A.identityPrincipalPartsModule n,W)}
    (w : A.PrincipalPartsCechWitness n W U hUW z) :
    ActualCech.differentialOne A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U
      (PrincipalPartsCechWitness.cochain A w) = 0 := by
  apply (ActualCech.differentialOne_eq_zero_iff _ _ _ _).2
  intro i j k
  exact w.cocycle i j k

/-- The actually produced finite original framed affine cover supports these
literal cocycles for every original global principal part. In particular n=1
is the order-one boundary data, without supplying a finite cover. -/
theorem exists_finite_principalPartsCechWitness [IsAffine S] (n : ℕ)
    (z : Γ(A.identityPrincipalPartsModule n,⊤)) :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      Nonempty (A.PrincipalPartsCechWitness n ⊤ (fun i => (U i).1)
        (fun _ => le_top) z) := by
  obtain ⟨s,U,η,hcover,hη,hinter,hflat⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover n
  exact ⟨s,U,hcover,A.exists_principalPartsCechWitness n ⊤
    (fun i => (U i).1) (fun _ => le_top) (fun i => (U i).2) z⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_principalPartsCechWitness
#print axioms VasiuICM.AbelianSchemeCore.exists_finite_principalPartsCechWitness
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.cochain_cycle
