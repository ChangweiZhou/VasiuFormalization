import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! A surjection after inverting one element has uniformly power-torsion cokernel
when its target is finitely generated. Localization maps are canonical.
Injectivity and finite-free resolution statements are separate. -/
noncomputable section
namespace VasiuICM
universe uA uM uN

theorem awayLocalizedSurjection_exists_cokernelPowerTorsion :
    ∀ (A : Type uA) [CommRing A] (M : Type uM) (N : Type uN)
      [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [Module.Finite A N] (t : A) (g : M →ₗ[A] N),
    let U := Submonoid.powers t
    Function.Surjective (IsLocalizedModule.map U
      (LocalizedModule.mkLinearMap U M) (LocalizedModule.mkLinearMap U N) g) →
    ∃ n : ℕ, Module.IsTorsionBy A (N ⧸ LinearMap.range g) (t ^ n) := by
  classical
  intro A _ M N _ _ _ _ _ t g U hsurj
  let C := N ⧸ LinearMap.range g
  let q : N →ₗ[A] C := (LinearMap.range g).mkQ
  let lN := LocalizedModule.mkLinearMap U N
  let lC := LocalizedModule.mkLinearMap U C
  have hex := LocalizedModule.map_exact U g q (LinearMap.exact_map_mkQ_range g)
  have hzero (c : C) : lC c = 0 := by
    obtain ⟨y, rfl⟩ := (LinearMap.range g).mkQ_surjective c
    rw [← IsLocalizedModule.map_apply U lN lC q y]
    exact (hex (lN y)).2 (hsurj (lN y))
  have htor : Module.IsTorsion' C U := by
    intro c
    exact (IsLocalizedModule.eq_zero_iff U lC).mp (hzero c)
  letI : Module.Finite A C := inferInstance
  obtain ⟨d, b, hb⟩ := Module.Finite.exists_fin (R := A) (M := C)
  let s : Fin (d + 1) → C := Fin.cases 0 b
  have hsub : Set.range b ⊆ Set.range s := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, rfl⟩
  have hs : Submodule.span A (Set.range s) = ⊤ := by
    apply top_unique
    rw [← hb]
    exact Submodule.span_mono hsub
  obtain ⟨j, hj⟩ := Submodule.exists_isTorsionBy htor (d + 1) (Nat.succ_ne_zero d) s hs
  exact ⟨Submodule.pOrder htor (s j), hj⟩

end VasiuICM
#print axioms VasiuICM.awayLocalizedSurjection_exists_cokernelPowerTorsion
