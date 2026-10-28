import RequestProject.Vasiu.OriginalPrincipalPartsBoundaryLine
import RequestProject.Vasiu.OriginalFieldCechBoundaryGeneration
import RequestProject.Vasiu.IdentityPrincipalPartsOpenDerivedObstruction

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Vanishing of the literal first-Cech-cokernel class is exactly a global
lift of the ORIGINAL principal part. No comparison with H1 is assumed. -/
theorem PrincipalPartsCechWitness.boundaryClass_eq_zero_iff
    {n : ℕ} {ι : Type u} {U : ι → A.carrier.Opens}
    (hcover : iSup U = ⊤) {z : Γ(A.identityPrincipalPartsModule n,⊤)}
    (w : A.PrincipalPartsCechWitness n ⊤ U (fun _ => le_top) z) :
    PrincipalPartsCechWitness.boundaryClass A w = 0 ↔
      ∃ s : Γ(A.identityDivisorModule n,⊤),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ s = z := by
  classical
  let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let L := A.identityDivisorModule n
  let P := A.identityPrincipalPartsModule n
  let inc := A.unitToIdentityDivisor n
  let π := A.identityPrincipalPartsProjection n
  let c : C1 A.hom O U := PrincipalPartsCechWitness.cochain A w
  let t : C0 A.hom L U := fun i => w.localLift i
  have hinct : mapOne A.hom U inc c = differential A.hom L U t := by
    funext ij
    exact w.difference ij.1 ij.2
  have hπt : mapZero A.hom U π t = restrictGlobal A.hom P U z := by
    funext i
    exact w.projection i
  have hπinc (V : A.carrier.Opens) (a : Γ(A.carrier,V)) :
      Scheme.Modules.Hom.app π V (Scheme.Modules.Hom.app inc V a) = 0 := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun f : O ⟶ P => Scheme.Modules.Hom.app f V)
        (A.identityDivisorShortComplex n).zero) a
  have hinj : Function.Injective (mapOne A.hom U inc) := by
    intro a b hab
    funext ij
    exact A.unitToIdentityDivisor_app_injective n _ (congrFun hab ij)
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := (LinearMap.exact_map_mkQ_range
      (differential A.hom O U) c).mp hz
    let v := t - mapZero A.hom U inc a
    have hv : differential A.hom L U v = 0 := by
      dsimp only [v]
      rw [map_sub,← mapOne_differential,ha,hinct,sub_self]
    let E := globalSectionsKernelEquiv A.hom L U hcover
    let s := E.symm ⟨v,hv⟩
    have hs (i : ι) : L.presheaf.map (homOfLE le_top).op s = v i :=
      congrArg (fun k => k.val i) (E.apply_symm_apply ⟨v,hv⟩)
    refine ⟨s,?_⟩
    let F : TopCat.Sheaf Ab A.carrier := ⟨P.presheaf,P.isSheaf⟩
    apply F.eq_of_locally_eq' U ⊤ (fun i => homOfLE le_top) (by rw [hcover])
    intro i
    rw [← moduleHom_app_restrict,hs]
    change Scheme.Modules.Hom.app π (U i)
      (w.localLift i - Scheme.Modules.Hom.app inc (U i) (a i)) = _
    rw [map_sub,hπinc,sub_zero]
    exact w.projection i
  · rintro ⟨s,hs⟩
    let b : C0 A.hom L U := restrictGlobal A.hom L U s
    have hπb : mapZero A.hom U π b = restrictGlobal A.hom P U z := by
      funext i
      change Scheme.Modules.Hom.app π (U i)
        (L.presheaf.map (homOfLE le_top).op s) = _
      rw [moduleHom_app_restrict,hs]
      rfl
    have hπv : mapZero A.hom U π (t-b) = 0 := by
      rw [map_sub,hπt,hπb,sub_self]
    have halocal (i : ι) : ∃ a : Γ(A.carrier,U i),
        Scheme.Modules.Hom.app inc (U i) a = (t-b) i := by
      apply A.identityPrincipalPartsProjection_section_kernel n (U i)
      exact congrFun hπv i
    choose a ha using halocal
    let a₀ : C0 A.hom O U := a
    have hinca : mapZero A.hom U inc a₀ = t-b := by
      funext i
      exact ha i
    have hδa : differential A.hom O U a₀ = c := by
      apply hinj
      rw [mapOne_differential,hinca,map_sub]
      have hb : differential A.hom L U b = 0 :=
        differential_restrictGlobal A.hom L U s
      rw [hb,sub_zero,hinct]
    exact (LinearMap.exact_map_mkQ_range (differential A.hom O U) c).mpr ⟨a₀,hδa⟩

/-- Equality of zero loci, not an unproved identification of cohomology groups. -/
theorem PrincipalPartsCechWitness.boundaryClass_eq_zero_iff_derived
    {n : ℕ} {ι : Type u} {U : ι → A.carrier.Opens}
    (hcover : iSup U = ⊤) {z : Γ(A.identityPrincipalPartsModule n,⊤)}
    (w : A.PrincipalPartsCechWitness n ⊤ U (fun _ => le_top) z) :
    PrincipalPartsCechWitness.boundaryClass A w = 0 ↔
      A.identityPrincipalPartsOpenDerivedObstruction n ⊤ z = 0 :=
  (PrincipalPartsCechWitness.boundaryClass_eq_zero_iff A hcover w).trans
    (A.identityPrincipalPartsOpenDerivedObstruction_eq_zero_iff n ⊤ z).symm

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundaryClass_eq_zero_iff
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundaryClass_eq_zero_iff_derived
