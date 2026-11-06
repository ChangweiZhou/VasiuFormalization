import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctor
import RequestProject.Reuse.WittCharPUnitizationChosenWindowCokernelNsmul
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uk uX uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (X Y : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (f g : X ⟶ Y) (r : ℕ)
  (hfg : g.toLinearMap = r • f.toLinearMap)
  (T : AugmentationNilAlgebra.{uA,uX} A)
include hfg in
theorem wittCharPRestrictedWindowNilFunctor_map_app_nsmul_of_eq :
  (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map g).app T).hom = r • (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map f).app T).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  exact wittCharPUnitizationChosenWindowCokernelMap_nsmul_of_eq p A k ρ hρ n hn T T.nilpotent
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span
    f.toLinearMap g.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm
    g.preserves_hodge g.frobenius_comm g.divided_comm r hfg
    X.quotient_projective Y.quotient_projective
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedWindowNilFunctor_map_app_nsmul_of_eq
#print axioms VasiuICM.wittCharPRestrictedWindowNilFunctor_map_app_nsmul_of_eq
