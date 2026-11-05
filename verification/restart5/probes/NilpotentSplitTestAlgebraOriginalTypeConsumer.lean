import RequestProject.Reuse.NilpotentSplitTestAlgebra

set_option pp.universes true

/-! Original-type consumer: actual Unitization, native augmentation and section,
and all nonunital algebra compatibility assumptions remain explicit. -/
universe uA uN uk

namespace NilpotentSplitOriginalConsumer

variable (A : Type uA) (N : Type uN) [CommRing A] [NonUnitalCommRing N]
  [Module A N] [IsScalarTower A N N] [SMulCommClass A N N]

abbrev consume_TestAlgebra : Type (max uA uN) :=
  VasiuNilpotentSplitTest.TestAlgebra A N

def consume_augmentation : Unitization A N →+* A :=
  VasiuNilpotentSplitTest.augmentation A N

def consume_sectionMap : A →+* Unitization A N :=
  VasiuNilpotentSplitTest.sectionMap A N

def consume_additiveSplitting : Unitization A N ≃+ A × N :=
  VasiuNilpotentSplitTest.additiveSplitting A N

theorem consume_augmentation_section (a : A) :
    (Unitization.fstHom A N).toRingHom (Unitization.inlRingHom A N a) = a :=
  VasiuNilpotentSplitTest.augmentation_section A N a

theorem consume_augmentation_section_comp :
    (Unitization.fstHom A N).toRingHom.comp (Unitization.inlRingHom A N) =
      RingHom.id A :=
  VasiuNilpotentSplitTest.augmentation_section_comp A N

theorem consume_augmentation_surjective :
    Function.Surjective (Unitization.fstHom A N).toRingHom :=
  VasiuNilpotentSplitTest.augmentation_surjective A N

theorem consume_section_injective : Function.Injective (Unitization.inlRingHom A N) :=
  VasiuNilpotentSplitTest.section_injective A N

theorem consume_multiplication_snd (x y : Unitization A N) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd + x.snd * y.snd :=
  VasiuNilpotentSplitTest.multiplication_snd A N x y

theorem consume_augmentation_kernel_iff (x : Unitization A N) :
    x ∈ RingHom.ker (Unitization.fstHom A N).toRingHom ↔ x.fst = 0 :=
  VasiuNilpotentSplitTest.augmentation_kernel_iff A N x

theorem consume_augmentation_kernel_coordinates (x : Unitization A N) :
    x ∈ RingHom.ker (Unitization.fstHom A N).toRingHom ↔
      ∃ y : N, x = (y : Unitization A N) :=
  VasiuNilpotentSplitTest.augmentation_kernel_coordinates A N x

theorem consume_characteristic (p : ℕ) [CharP A p] : CharP (Unitization A N) p :=
  VasiuNilpotentSplitTest.characteristic A N p

variable (k : Type uk) [CommRing k]

def consume_residue (ρ : A →+* k) : Unitization A N →+* k :=
  VasiuNilpotentSplitTest.residue A N ρ

theorem consume_residue_surjective (ρ : A →+* k) (hρ : Function.Surjective ρ) :
    Function.Surjective (ρ.comp (Unitization.fstHom A N).toRingHom) :=
  VasiuNilpotentSplitTest.residue_surjective A N ρ hρ

theorem consume_residue_kernel_pow_eq_bot (ρ : A →+* k) (n m : ℕ)
    (hbase : (RingHom.ker ρ) ^ n = ⊥)
    (hnil : (RingHom.ker (Unitization.fstHom A N).toRingHom) ^ m = ⊥) :
    (RingHom.ker (ρ.comp (Unitization.fstHom A N).toRingHom)) ^ (n * m) = ⊥ :=
  VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A N ρ n m hbase hnil

end NilpotentSplitOriginalConsumer
