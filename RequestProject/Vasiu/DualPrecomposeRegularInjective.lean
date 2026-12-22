import RequestProject.Vasiu.OriginalDivisorFiltrationMaps
import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.Vasiu.IdealDivisorMapInjective
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite nonZeroDivisors
namespace VasiuICM
open Scheme.Modules

/-- Evaluation on a genuine frame detects actual local dual sections. -/
theorem dual_eval_frame_injective {X : Scheme.{u}} {M : X.Modules}
    {U : X.Opens} (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U) :
    Function.Injective (fun f : Γ(dual M,U) => f.eval ξ) := by
  intro f g hfg
  change f.eval ξ = g.eval ξ at hfg
  have hf := localLinearHom_eq_smul_frameLocalHom_restrict ξ hξ le_rfl f
  have hg := localLinearHom_eq_smul_frameLocalHom_restrict ξ hξ le_rfl g
  simp only [homOfLE_refl,op_id,M.presheaf.map_id,ConcreteCategory.id_apply] at hf hg
  rw [hf,hg,hfg]

/-- Dual precomposition is injective if its value on a section is a regular
multiple of a genuine frame. No desired dual-map monicity is assumed. -/
theorem dual_precompose_app_injective_of_regular_frame
    {X : Scheme.{u}} {M N : X.Modules} (φ : N ⟶ M) (U : X.Opens)
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U) (ζ : Γ(N,U))
    (t : Γ(X,U)) (ht : t ∈ nonZeroDivisors Γ(X,U))
    (hφ : Hom.app φ U ζ = t • ξ) :
    Function.Injective (Hom.app (localHomPrecompose (P := SheafOfModules.unit X.ringCatSheaf) φ) U) := by
  intro f g hfg
  apply dual_eval_frame_injective ξ hξ
  have he := congrArg (fun a : Γ(dual N,U) => a.eval ζ) hfg
  change f.eval (Hom.app φ U ζ) = g.eval (Hom.app φ U ζ) at he
  rw [hφ] at he
  change (f.eval) (t • ξ) = (g.eval) (t • ξ) at he
  rw [_root_.map_smul,_root_.map_smul] at he
  apply sub_eq_zero.mp
  exact (mem_nonZeroDivisors_iff_right.mp ht) (f.eval ξ - g.eval ξ)
    (by rw [sub_mul]; simpa only [smul_eq_mul,mul_comm] using! sub_eq_zero.mpr he)

/-- Local injectivity of a module-sheaf map on arbitrarily small affine
neighborhoods implies arbitrary-open injectivity, by sheaf separatedness. -/
theorem moduleHom_app_injective_of_affine_neighborhoods
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (hlocal : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ U ∧ Function.Injective (Hom.app φ V.1))
    (U : X.Opens) : Function.Injective (Hom.app φ U) := by
  intro a b hab
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro x hx
  obtain ⟨V,hxV,hVU,hV⟩ := hlocal U x hx
  refine ⟨V.1,hVU,hxV,?_⟩
  apply hV
  have hn := φ.mapPresheaf.naturality (homOfLE hVU).op
  exact (ConcreteCategory.congr_hom hn a).trans
    ((congrArg (fun z => N.presheaf.map (homOfLE hVU).op z) hab).trans
      (ConcreteCategory.congr_hom hn b).symm)

theorem moduleHom_mono_of_app_injective {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) (hφ : ∀ U, Function.Injective (Hom.app φ U)) : Mono φ := by
  constructor
  intro P f g hfg
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply hφ U
  exact congrArg (fun k => Hom.app k U s) hfg

end VasiuICM
#print axioms VasiuICM.dual_precompose_app_injective_of_regular_frame
#print axioms VasiuICM.moduleHom_app_injective_of_affine_neighborhoods
