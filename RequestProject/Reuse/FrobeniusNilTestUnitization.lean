import RequestProject.Reuse.FrobeniusNilTestTwist
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
local instance unitizationFactorCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
def theta : (Unitization A (Carrier A p X)) →+* (Unitization A X) := by
  exact {
    toFun := fun x => ⟨(frobenius A p) x.fst, (of A p X).symm x.snd⟩
    map_one' := by
      apply Unitization.ext
      · exact map_one (frobenius A p)
      · rfl
    map_mul' := by
      intro x y
      apply Unitization.ext
      · exact map_mul (frobenius A p) x.fst y.fst
      · rfl
    map_zero' := by
      apply Unitization.ext
      · exact map_zero (frobenius A p)
      · rfl
    map_add' := by
      intro x y
      apply Unitization.ext
      · exact map_add (frobenius A p) x.fst y.fst
      · rfl }

omit ht hc in
theorem theta_fst (x : (Unitization A (Carrier A p X))) : (theta A p X x).fst = (frobenius A p) x.fst := by
  rfl

omit ht hc in
theorem theta_snd (x : (Unitization A (Carrier A p X))) : (theta A p X x).snd = (of A p X).symm x.snd := by
  rfl

omit ht hc in
theorem theta_inr (x : X) : theta A p X ((of A p X x) : (Unitization A (Carrier A p X))) = (x : (Unitization A X)) := by
  apply Unitization.ext
  · exact map_zero (frobenius A p)
  · rfl

theorem augmentation_theta : (VasiuNilpotentSplitTest.augmentation A X).comp (theta A p X) = (frobenius A p).comp (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)) := by
  rfl

omit ht hc in
theorem theta_section : (theta A p X).comp (VasiuNilpotentSplitTest.sectionMap A (Carrier A p X)) = (VasiuNilpotentSplitTest.sectionMap A X).comp (frobenius A p) := by
  apply RingHom.ext
  intro a
  apply Unitization.ext <;> rfl

def phi : (Unitization A X) →+* (Unitization A (Carrier A p X)) := by
  exact VasiuNilpotentSplitTest.map A X (Carrier A p X) (frobeniusHom A p X)

theorem phi_fst (x : (Unitization A X)) : (phi A p X x).fst = x.fst := by
  exact VasiuNilpotentSplitTest.map_fst A X (Carrier A p X) (frobeniusHom A p X) x

theorem phi_snd (x : (Unitization A X)) : (phi A p X x).snd = of A p X (frobeniusValue A p X x.snd) := by
  exact VasiuNilpotentSplitTest.map_snd A X (Carrier A p X) (frobeniusHom A p X) x

theorem augmentation_phi : (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)).comp (phi A p X) = (VasiuNilpotentSplitTest.augmentation A X) := by
  exact VasiuNilpotentSplitTest.augmentation_map A X (Carrier A p X) (frobeniusHom A p X)

theorem phi_section : (phi A p X).comp (VasiuNilpotentSplitTest.sectionMap A X) = (VasiuNilpotentSplitTest.sectionMap A (Carrier A p X)) := by
  exact VasiuNilpotentSplitTest.map_section A X (Carrier A p X) (frobeniusHom A p X)

theorem theta_phi : (theta A p X).comp (phi A p X) = frobenius (Unitization A X) p := by
  apply RingHom.ext
  intro z
  induction z with
  | inl_add_inr a x =>
    change theta A p X (phi A p X (Unitization.inl a + (x : (Unitization A X)))) = _
    rw [map_add, map_add, map_add]
    apply congrArg₂ (fun y z : (Unitization A X) => y + z)
    · have hp := RingHom.congr_fun (phi_section A p X) a
      have ht := RingHom.congr_fun (theta_section A p X) a
      change theta A p X (phi A p X ((VasiuNilpotentSplitTest.sectionMap A X) a)) = _
      rw [show phi A p X ((VasiuNilpotentSplitTest.sectionMap A X) a) = (VasiuNilpotentSplitTest.sectionMap A (Carrier A p X)) a from hp]
      exact ht.trans ((VasiuNilpotentSplitTest.sectionMap A X).map_frobenius p a)
    · change theta A p X (VasiuNilpotentSplitTest.map A X (Carrier A p X) (frobeniusHom A p X) (x : (Unitization A X))) = _
      rw [VasiuNilpotentSplitTest.map_inr, frobeniusHom_apply, theta_inr]
      exact inr_frobeniusValue A p X x

theorem theta_kernel_injective (x y : (Unitization A (Carrier A p X))) (hx : x ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (hy : y ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (hxy : theta A p X x = theta A p X y) : x = y := by
  apply Unitization.ext
  · exact (show x.fst = 0 from hx).trans (show y.fst = 0 from hy).symm
  · apply (of A p X).symm.injective
    have hh := congrArg (fun z : (Unitization A X) => z.snd) hxy
    exact hh

theorem theta_kernel_lift (y : (Unitization A X)) (hy : y ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) : ∃ x : (Unitization A (Carrier A p X)), x ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)) ∧ theta A p X x = y := by
  refine ⟨⟨0, of A p X y.snd⟩, rfl, ?_⟩
  apply Unitization.ext
  · exact (map_zero (frobenius A p)).trans (show y.fst = 0 from hy).symm
  · rfl

end VasiuFrobeniusNilTest
set_option pp.universes true
#check @VasiuFrobeniusNilTest.theta
#print axioms VasiuFrobeniusNilTest.theta
#check @VasiuFrobeniusNilTest.theta_fst
#print axioms VasiuFrobeniusNilTest.theta_fst
#check @VasiuFrobeniusNilTest.theta_snd
#print axioms VasiuFrobeniusNilTest.theta_snd
#check @VasiuFrobeniusNilTest.theta_inr
#print axioms VasiuFrobeniusNilTest.theta_inr
#check @VasiuFrobeniusNilTest.augmentation_theta
#print axioms VasiuFrobeniusNilTest.augmentation_theta
#check @VasiuFrobeniusNilTest.theta_section
#print axioms VasiuFrobeniusNilTest.theta_section
#check @VasiuFrobeniusNilTest.phi
#print axioms VasiuFrobeniusNilTest.phi
#check @VasiuFrobeniusNilTest.phi_fst
#print axioms VasiuFrobeniusNilTest.phi_fst
#check @VasiuFrobeniusNilTest.phi_snd
#print axioms VasiuFrobeniusNilTest.phi_snd
#check @VasiuFrobeniusNilTest.augmentation_phi
#print axioms VasiuFrobeniusNilTest.augmentation_phi
#check @VasiuFrobeniusNilTest.phi_section
#print axioms VasiuFrobeniusNilTest.phi_section
#check @VasiuFrobeniusNilTest.theta_phi
#print axioms VasiuFrobeniusNilTest.theta_phi
#check @VasiuFrobeniusNilTest.theta_kernel_injective
#print axioms VasiuFrobeniusNilTest.theta_kernel_injective
#check @VasiuFrobeniusNilTest.theta_kernel_lift
#print axioms VasiuFrobeniusNilTest.theta_kernel_lift
