import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowLinearPFactor
import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowOptionalRange
import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowIteratedIdealImage
import RequestProject.Reuse.WeakFrameWindowFactorUpgrade
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
theorem wittCharPRestrictedFrobeniusWindow_optional_exists_nested_p_factor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ ∃ a : X →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X),
      ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X))).comp a = ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X).toLinearMap ∧
      ∃ gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))),
        gamma.toLinearMap = ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X))).toLinearMap.comp (((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X)).toLinearMap.comp a) ∧
        ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))))).comp gamma.toLinearMap =
          (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X) ≫ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X)) ≫ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X)))).toLinearMap := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  intro hnil
  obtain ⟨j, hj, a, ha⟩ := wittCharPRestrictedFrobeniusWindowNatTransIterate_exists_linear_p_factor p A k ρ hρ n hn X hnil
  obtain ⟨m, hm, hg⟩ := wittCharPRestrictedFrobeniusWindow_optional_exists_ideal_range p A k ρ hρ n hn X hnil
  let f : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) := ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X)
  let g : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X) := ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X)
  let bmap : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) := (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map g
  let gmap : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X) ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) := (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).map g
  let cmap : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) := (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map gmap
  have hgm : LinearMap.range gmap.toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) :=
    wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X) g hg m
  have hbH : ∀ y : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X), bmap.toLinearMap y ∈ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)).hodge :=
    wittCharPRestrictedFrobeniusWindowFunctorIterate_map_mem_hodge p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X) g hg j
  have hb : ∀ y : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X), (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • y = 0 → bmap.toLinearMap y = 0 :=
    wittCharPRestrictedFrobeniusWindowFunctorIterate_map_kills_p_torsion p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X) g hg j
  have hc : ∀ z : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)), (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • z = 0 → cmap.toLinearMap z = 0 :=
    wittCharPRestrictedFrobeniusWindowFunctorIterate_map_kills_p_torsion p A k ρ hρ n hn ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) gmap hgm j
  have hr : (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) := map_natCast _ _
  let gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) := weakFrameWindowFactorUpgrade (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)
    (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) hr f bmap cmap a ha hbH hb hc
  refine ⟨j, m, hj, hm, a, ha, gamma, ?_, ?_⟩
  · rfl
  · exact weakFrameWindowFactorUpgrade_scalar_factor (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)
      (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) hr f bmap cmap a ha hbH hb hc
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFrobeniusWindow_optional_exists_nested_p_factor
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindow_optional_exists_nested_p_factor
