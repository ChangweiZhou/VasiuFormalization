import RequestProject.Vasiu.ActualCechModuleIsoTransport
import RequestProject.Vasiu.PullbackUnitSectionReadback

/-! Isolated native-unit pure-cochain and pure-class
readback. No tensor equivalence is chosen here; the statement applies to the
literal output of any already-proved canonical chart readback. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X Y T : Scheme.{u}} (f : X ⟶ Y) (q : X ⟶ T)
    {ι : Type u} (U : ι → Y.Opens)

def unitPullbackPureC1 (d : Γ(T,⊤))
    (c : ∀ ij : ι × ι, Γ(Y,U ij.1 ⊓ U ij.2)) :
    C1 q ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
      (fun i => f ⁻¹ᵁ U i) :=
  fun ij => (q.appLE ⊤ (f ⁻¹ᵁ (U ij.1 ⊓ U ij.2)) (by simp)).hom d •
    pullbackLocalSection (L := SheafOfModules.unit Y.ringCatSheaf) f
      (c ij : Γ((SheafOfModules.unit Y.ringCatSheaf : Y.Modules),U ij.1 ⊓ U ij.2))

def unitRingPullbackC1 (c : ∀ ij : ι × ι, Γ(Y,U ij.1 ⊓ U ij.2)) :
    C1 q (SheafOfModules.unit X.ringCatSheaf) (fun i => f ⁻¹ᵁ U i) :=
  fun ij => (f.app (U ij.1 ⊓ U ij.2)).hom (c ij)

theorem moduleIsoUnit_pureC1 (d : Γ(T,⊤))
    (c : ∀ ij : ι × ι, Γ(Y,U ij.1 ⊓ U ij.2)) :
    moduleIsoC1 q (fun i => f ⁻¹ᵁ U i) (pullbackUnitIso f)
        (unitPullbackPureC1 f q U d c) = d • unitRingPullbackC1 f q U c := by
  funext ij
  change Hom.app (pullbackUnitIso f).hom (f ⁻¹ᵁ (U ij.1 ⊓ U ij.2))
      ((q.appLE ⊤ (f ⁻¹ᵁ (U ij.1 ⊓ U ij.2)) (by simp)).hom d •
        pullbackLocalSection (L := SheafOfModules.unit Y.ringCatSheaf) f
          (c ij : Γ((SheafOfModules.unit Y.ringCatSheaf : Y.Modules),U ij.1 ⊓ U ij.2))) =
    (q.appLE ⊤ (f ⁻¹ᵁ (U ij.1 ⊓ U ij.2)) (by simp)).hom d •
      (f.app (U ij.1 ⊓ U ij.2)).hom (c ij)
  rw [Hom.app_smul]
  exact congrArg (fun a => (q.appLE ⊤ (f ⁻¹ᵁ (U ij.1 ⊓ U ij.2))
    (by simp)).hom d • a)
    (pullbackUnitIso_hom_app_pullbackLocalSection f (U ij.1 ⊓ U ij.2) (c ij))

theorem moduleIsoUnit_pureClass (d : Γ(T,⊤))
    (c : ∀ ij : ι × ι, Γ(Y,U ij.1 ⊓ U ij.2)) :
    moduleIsoFirstCokernel q (fun i => f ⁻¹ᵁ U i) (pullbackUnitIso f)
      ((LinearMap.range (differential q
        ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
        (fun i => f ⁻¹ᵁ U i))).mkQ (unitPullbackPureC1 f q U d c)) =
      (LinearMap.range (differential q (SheafOfModules.unit X.ringCatSheaf)
        (fun i => f ⁻¹ᵁ U i))).mkQ (d • unitRingPullbackC1 f q U c) := by
  exact (moduleIsoFirstCokernel_mkQ q (fun i => f ⁻¹ᵁ U i) (pullbackUnitIso f)
    (unitPullbackPureC1 f q U d c)).trans
      (congrArg ((LinearMap.range (differential q (SheafOfModules.unit X.ringCatSheaf)
        (fun i => f ⁻¹ᵁ U i))).mkQ) (moduleIsoUnit_pureC1 f q U d c))

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.moduleIsoUnit_pureClass
