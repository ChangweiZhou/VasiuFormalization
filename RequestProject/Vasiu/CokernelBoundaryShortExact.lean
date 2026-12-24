import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! A split degree-zero projection in two exact rows
produces the concrete short exact cokernel row. This is not a cohomology or
finiteness assumption. Every comparison retains its original quotient map. -/
noncomputable section
universe u
namespace VasiuICM
variable {R O0 O1 L0 L1 P : Type u} [CommRing R]
  [AddCommGroup O0] [Module R O0] [AddCommGroup O1] [Module R O1]
  [AddCommGroup L0] [Module R L0] [AddCommGroup L1] [Module R L1]
  [AddCommGroup P] [Module R P]

theorem exists_cokernel_boundary_shortExact
    (i0 : O0 →ₗ[R] L0) (p0 : L0 →ₗ[R] P)
    (i1 : O1 →ₗ[R] L1) (p1 : L1 →ₗ[R] P)
    (dO : O0 →ₗ[R] O1) (dL : L0 →ₗ[R] L1)
    (hex0 : Function.Exact i0 p0) (hex1 : Function.Exact i1 p1)
    (hi1 : Function.Injective i1) (hp1 : Function.Surjective p1)
    (hcomm : dL.comp i0 = i1.comp dO) (hpzero : p1.comp dL = 0)
    (t : P →ₗ[R] L0) (ht : p0.comp t = LinearMap.id)
    (c : P →ₗ[R] O1) (hc : dL.comp t = i1.comp c) :
    let b := (LinearMap.range dO).mkQ.comp c
    ∃ (j : ((O1 ⧸ LinearMap.range dO) ⧸ LinearMap.range b) →ₗ[R]
        (L1 ⧸ LinearMap.range dL))
      (ρ : (L1 ⧸ LinearMap.range dL) →ₗ[R] P),
      Function.Injective j ∧ Function.Exact j ρ ∧ Function.Surjective ρ ∧
      (∀ x : O1, j ((LinearMap.range b).mkQ ((LinearMap.range dO).mkQ x)) =
        (LinearMap.range dL).mkQ (i1 x)) ∧
      (∀ x : L1, ρ ((LinearMap.range dL).mkQ x) = p1 x) := by
  dsimp only
  let b := (LinearMap.range dO).mkQ.comp c
  let j0 : (O1 ⧸ LinearMap.range dO) →ₗ[R] (L1 ⧸ LinearMap.range dL) :=
    (LinearMap.range dO).liftQ ((LinearMap.range dL).mkQ.comp i1) (by
      rintro _ ⟨a,rfl⟩
      change (LinearMap.range dL).mkQ (i1 (dO a)) = 0
      have h : dL (i0 a) = i1 (dO a) := LinearMap.congr_fun hcomm a
      rw [← h]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨i0 a,rfl⟩)
  let ρ : (L1 ⧸ LinearMap.range dL) →ₗ[R] P :=
    (LinearMap.range dL).liftQ p1 (by
      rintro _ ⟨a,rfl⟩
      exact LinearMap.congr_fun hpzero a)
  have hjb (p : P) : j0 (b p) = 0 := by
    change (LinearMap.range dL).mkQ (i1 (c p)) = 0
    have h : dL (t p) = i1 (c p) := LinearMap.congr_fun hc p
    rw [← h]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨t p,rfl⟩
  have hbj : Function.Exact b j0 := by
    intro q
    constructor
    · intro hq
      obtain ⟨x,rfl⟩ := (LinearMap.range dO).mkQ_surjective q
      change (LinearMap.range dL).mkQ (i1 x) = 0 at hq
      obtain ⟨l,hl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
      let p := p0 l
      have hpt : p0 (t p) = p := LinearMap.congr_fun ht p
      have hzero : p0 (l - t p) = 0 := by rw [map_sub,hpt]; exact sub_self _
      obtain ⟨a,ha⟩ := (hex0 (l - t p)).mp hzero
      have he : dO a = x - c p := by
        apply hi1
        calc
          i1 (dO a) = dL (i0 a) := (LinearMap.congr_fun hcomm a).symm
          _ = dL l - dL (t p) := by rw [ha,map_sub]
          _ = i1 x - i1 (c p) := by
            have hcp : dL (t p) = i1 (c p) := LinearMap.congr_fun hc p
            rw [hl,hcp]
          _ = i1 (x - c p) := (map_sub i1 x (c p)).symm
      refine ⟨p,?_⟩
      change (LinearMap.range dO).mkQ (c p) = (LinearMap.range dO).mkQ x
      symm
      exact (Submodule.Quotient.eq _).mpr ⟨a,he⟩
    · rintro ⟨p,rfl⟩
      exact hjb p
  have hjρ : Function.Exact j0 ρ := by
    intro q
    obtain ⟨x,rfl⟩ := (LinearMap.range dL).mkQ_surjective q
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := (hex1 x).mp hx
      exact ⟨(LinearMap.range dO).mkQ a,congrArg (LinearMap.range dL).mkQ ha⟩
    · rintro ⟨a,ha⟩
      obtain ⟨y,rfl⟩ := (LinearMap.range dO).mkQ_surjective a
      have hy : p1 (i1 y) = 0 := (hex1 (i1 y)).mpr ⟨y,rfl⟩
      exact (congrArg ρ ha).symm.trans hy
  let j := (LinearMap.range b).liftQ j0 (by
    rintro _ ⟨p,rfl⟩
    exact hjb p)
  have hj : Function.Injective j := LinearMap.injective_range_liftQ_of_exact hbj
  have he : Function.Exact j ρ := by
    intro q
    constructor
    · intro hq
      obtain ⟨a,ha⟩ := (hjρ q).mp hq
      exact ⟨(LinearMap.range b).mkQ a,ha⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨a,rfl⟩ := (LinearMap.range b).mkQ_surjective a
      exact (hjρ (j0 a)).mpr ⟨a,rfl⟩
  refine ⟨j,ρ,hj,he,?_,fun _ => rfl,fun _ => rfl⟩
  intro p
  obtain ⟨x,hx⟩ := hp1 p
  exact ⟨(LinearMap.range dL).mkQ x,hx⟩

end VasiuICM
#print axioms VasiuICM.exists_cokernel_boundary_shortExact
