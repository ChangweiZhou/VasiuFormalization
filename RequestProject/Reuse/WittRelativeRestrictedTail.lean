import RequestProject.Reuse.WittRelativeKernelRestrictedShift

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
  (f : A →+* B) (h : (RingHom.ker f)^2 = ⊥)
local notation "J" => wittRestrictedIdeal p A (RingHom.ker f)
local notation "K" => RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B)

/-- The literal finite-support relative ideal lies in the full Witt map kernel. -/
def wittRelativeRestrictedToKernel : J →ₗ[WittVector p A] K where
  toFun z := ⟨z, (WittVector.map_eq_zero_iff f).mpr z.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Square-zero coefficient tail restricted to the actual finite-support relative ideal. -/
def wittRelativeRestrictedTail : J →ₛₗ[WittVector.frobenius (p := p) (R := A)] J where
  toFun z := ⟨wittRelativeKernelDividedFrobenius p A B f h (wittRelativeRestrictedToKernel p A B f z),
    wittRelativeKernelDividedFrobenius_restricted p A B f h (RingHom.ker f) 2 h le_rfl
      (wittRelativeRestrictedToKernel p A B f z) z.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact congrArg (fun z : K => (z : WittVector p A))
      ((wittRelativeKernelDividedFrobenius p A B f h).map_add
        (wittRelativeRestrictedToKernel p A B f x) (wittRelativeRestrictedToKernel p A B f y))
  map_smul' a z := by
    apply Subtype.ext
    exact congrArg (fun z : K => (z : WittVector p A))
      ((wittRelativeKernelDividedFrobenius p A B f h).map_smulₛₗ a
        (wittRelativeRestrictedToKernel p A B f z))

theorem wittRelativeRestrictedTail_coeff (z : J) (n : ℕ) :
    (wittRelativeRestrictedTail p A B f h z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+1) := rfl

theorem wittRelativeRestrictedTail_iterate_coeff (z : J) (r n : ℕ) :
    (((wittRelativeRestrictedTail p A B f h)^[r]) z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+r) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', wittRelativeRestrictedTail_coeff, ih]
    congr 1
    omega

/-- Nilpotence is elementwise, from the finite support of each relative Witt vector. -/
theorem wittRelativeRestrictedTail_locally_nilpotent (z : J) :
    ∃ r : ℕ, ((wittRelativeRestrictedTail p A B f h)^[r]) z = 0 := by
  obtain ⟨N,hN⟩ := wittRestrictedIdeal_nilpotent_finite_support p A (RingHom.ker f) 2 h z z.property
  refine ⟨N, ?_⟩
  apply Subtype.ext
  apply WittVector.ext
  intro n
  rw [wittRelativeRestrictedTail_iterate_coeff]
  simpa only [Submodule.coe_zero, WittVector.zero_coeff] using! hN (n+N) (Nat.le_add_left _ _)

variable (R : Type*) [CommRing R] (s : R →+* WittVector p A) (τ : R →+* R)
  (hτ : ∀ r : R, s (τ r) = WittVector.frobenius (s r))

/-- Restriction through a Frobenius-compatible coefficient map retains the native scalar action. -/
def wittRelativeRestrictedTailScalar :
    letI := Module.compHom J s;
    J →ₛₗ[τ] J := by
  letI := Module.compHom J s
  exact { (wittRelativeRestrictedTail p A B f h).toAddMonoidHom with
    map_smul' := by
      intro r z
      change wittRelativeRestrictedTail p A B f h (s r • z) = s (τ r) • wittRelativeRestrictedTail p A B f h z
      rw [(wittRelativeRestrictedTail p A B f h).map_smulₛₗ, hτ] }

theorem wittRelativeRestrictedTailScalar_coeff (z : J) (n : ℕ) :
    letI := Module.compHom J s;
    (wittRelativeRestrictedTailScalar p A B f h R s τ hτ z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+1) := rfl

theorem wittRelativeRestrictedTailScalar_locally_nilpotent (z : J) :
    letI := Module.compHom J s;
    ∃ r : ℕ, ((wittRelativeRestrictedTailScalar p A B f h R s τ hτ)^[r]) z = 0 := by
  exact wittRelativeRestrictedTail_locally_nilpotent p A B f h z

end VasiuICM
