import RequestProject.Reuse.WittCharPUnitizationRelativeCokernelMaps
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uZ uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXTensorCoherence : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYTensorCoherence : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
variable (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (j : ℕ) (hj : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))^j = ⊥)
  (ψ : Y →ₙₐ[A] Z)
local instance charZTensorCoherence : CharP (Unitization A Z) p := VasiuNilpotentSplitTest.characteristic A Z p

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPUnitizationRelativeTensorMap_id :
  letI := (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)) (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P X d hd (NonUnitalAlgHom.id A X)) = LinearMap.id := by
  letI := (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)) (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  apply TensorProduct.ext
  ext z v
  change (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P X d hd (NonUnitalAlgHom.id A X)) (z ⊗ₜ[_] v) = z ⊗ₜ[_] v
  rw [wittCharPUnitizationRelativeTensorMap_tmul]
  congr 1
  apply Subtype.ext
  change WittVector.map (VasiuNilpotentSplitTest.map A X X (NonUnitalAlgHom.id A X)) (z : WittVector p (Unitization A X)) = z
  rw [VasiuNilpotentSplitTest.map_id, WittVector.map_id]
  rfl

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPUnitizationRelativeTensorMap_comp :
  letI := (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)) (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)) (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  letI := (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)) (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Z) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))) (((wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)));
  (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn Y e he P Z j hj ψ).comp (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P Y e he φ) = (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P Z j hj (ψ.comp φ)) := by
  letI := (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)) (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)) (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  letI := (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)) (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Z) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))) (((wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)))
  apply TensorProduct.ext
  ext z v
  change (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn Y e he P Z j hj ψ) ((wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P Y e he φ) (z ⊗ₜ[_] v)) = (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P Z j hj (ψ.comp φ)) (z ⊗ₜ[_] v)
  simp only [wittCharPUnitizationRelativeTensorMap_tmul]
  congr 1
  apply Subtype.ext
  change WittVector.map (VasiuNilpotentSplitTest.map A Y Z ψ) (WittVector.map (VasiuNilpotentSplitTest.map A X Y φ) (z : WittVector p (Unitization A X))) = WittVector.map (VasiuNilpotentSplitTest.map A X Z (ψ.comp φ)) z
  rw [← VasiuNilpotentSplitTest.map_comp A X Y φ Z ψ]
  rfl

end VasiuICM
