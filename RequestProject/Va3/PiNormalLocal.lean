import RequestProject.Va3.FlatTorsion
import RequestProject.Foundations.GenericClopenIdempotent

/-!
# `π`-normality in local form, and density of the generic part

`PiNormal g π` (`Va3/FlatTorsion.lean`) gives, for the global section `g.appTop π` of the source, the
local hypotheses of `IntegralBirational.isClopen_closure_of_piNormal`: no torsion on affine opens and
integral closedness in the sections over the basic open (`htors_of_piNormal`, `hclosed_of_piNormal`).
Without torsion, the basic open of `π` is dense (`dense_basicOpen_of_torsion`).
-/

namespace VasiuICM.FlatTorsion

open AlgebraicGeometry CategoryTheory VasiuICM.IntegralBirational

universe u

variable {X S : Scheme.{u}} (g : X ⟶ S) (π : Γ(S, ⊤))

theorem resTo_appTop (W : X.Opens) : resTo (g.appTop π) W = g.appLE ⊤ W le_top π := by
  simp [resTo, Scheme.Hom.appLE, Scheme.Hom.appTop] <;> rfl

theorem htors_of_piNormal (h : PiNormal g π) :
    ∀ V : X.Opens, IsAffineOpen V → ∀ (n : ℕ) (r : Γ(X, V)),
      resTo (g.appTop π) V ^ n * r = 0 → r = 0 := by
  intro V hV n r hr
  rw [resTo_appTop] at hr
  exact (h V hV).1 n r hr

theorem closed_of_away {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (s : A)
    [IsLocalization.Away s L]
    (hcl : ∀ x : Localization.Away s, IsIntegral A x → ∃ a : A, algebraMap A _ a = x) :
    ∀ x : L, IsIntegral A x → ∃ a : A, algebraMap A L a = x := by
  intro x hx
  let e := IsLocalization.algEquiv (Submonoid.powers s) L (Localization.Away s)
  obtain ⟨a, ha⟩ := hcl (e x) (hx.map e)
  exact ⟨a, e.injective (by rw [AlgEquiv.commutes]; exact ha)⟩

theorem hclosed_of_piNormal (h : PiNormal g π) :
    ∀ V : X.Opens, IsAffineOpen V → ∀ x : Γ(X, X.basicOpen (resTo (g.appTop π) V)),
      IsIntegral Γ(X, V) x → ∃ a : Γ(X, V), algebraMap _ _ a = x := by
  intro V hV
  have key := (h V hV).2
  rw [← resTo_appTop g π V] at key
  haveI := hV.isLocalization_basicOpen (resTo (g.appTop π) V)
  exact closed_of_away _ key

/-- **Without `π`-torsion, the generic part is dense.** -/
theorem dense_basicOpen_of_torsion (π : Γ(X, ⊤))
    (htors : ∀ V : X.Opens, IsAffineOpen V → ∀ (n : ℕ) (r : Γ(X, V)),
      resTo π V ^ n * r = 0 → r = 0) :
    Dense ((X.basicOpen π : X.Opens) : Set X) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hx⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx hO
  set s := resTo π V
  have hne : X.basicOpen s ≠ ⊥ := by
    intro hbot
    have hnil : IsNilpotent s :=
      (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hV.isCompact _).2 hbot
    obtain ⟨n, hn⟩ := hnil
    have h1 : (1 : Γ(X, V)) = 0 := htors V hV n 1 (by rw [mul_one, hn])
    have : V = ⊥ := by rw [← X.basicOpen_one (U := V), h1, Scheme.basicOpen_zero]
    exact absurd hxV (by rw [this]; simp)
  obtain ⟨y, hy⟩ : ((X.basicOpen s : X.Opens) : Set X).Nonempty := by
    by_contra hc
    exact hne ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).1 hc)
  have hy' : y ∈ ((V ⊓ X.basicOpen π : X.Opens) : Set X) := by
    have : X.basicOpen s = V ⊓ X.basicOpen π := by
      simp only [s, resTo, Scheme.basicOpen_res]
    rw [← this]; exact hy
  exact ⟨y, hVO hy'.1, hy'.2⟩

end VasiuICM.FlatTorsion
