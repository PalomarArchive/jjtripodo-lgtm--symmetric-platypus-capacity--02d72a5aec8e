module
public import PlatypusReceiverEntropy
public import PlatypusPhysicalOptimizer

/-!
The symmetric platypus channel at the amplitude fixed in `PlatypusChannel`,
with arbitrary positive semidefinite trace-one complex input matrices on all
tensor powers. Entropy uses natural logarithms internally; the optimum and
regularized quantities in the statement below are expressed in bits.
-/

@[expose] public section
namespace PlatypusCapacity
set_option maxHeartbeats 700000
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors PlatypusPhysicalDensity
open PlatypusSectorAverage PlatypusSectorEnsemble PlatypusConcreteBudget
open PlatypusOptimizerSpectrum PlatypusTraceExpVariational PlatypusPhysicalDecompose
open PlatypusPhysicalReceiver PlatypusNormalizedEnsemble PlatypusReceiverEntropy
open PlatypusPhysicalOptimizer
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Dens (ι : Type*) [Fintype ι] [DecidableEq ι] := {ρ : Matrix (ι → A) (ι → A) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

noncomputable def coherentNats (ρ : Dens ι) : ℝ :=
  matEntropy (receiver_psd ρ.2.1).isHermitian - matEntropy (environment_psd ρ.2.1).isHermitian

noncomputable def coherentBits (ρ : Dens ι) : ℝ := coherentNats ρ / Real.log 2

noncomputable def optimizer (ι : Type*) [Fintype ι] [DecidableEq ι] : Dens ι :=
  ⟨optInput (ι := ι), optInput_psd (ι := ι), optInput_trace (ι := ι)⟩

theorem coherentNats_upper (ρ : Dens ι) :
    coherentNats ρ ≤ (Fintype.card ι : ℝ) * Real.log phi := by
  let X := ρ.val
  have Xp : X.PosSemidef := ρ.2.1
  have Xtr : X.trace.re = 1 := by
    change ρ.val.trace.re = 1
    rw [ρ.2.2,Complex.one_re]
  let p := sectorMass X
  let ω := normBlock X
  have hp : ∀ S, 0 ≤ p S := sectorMass_nonneg Xp
  have hp1 : ∑ S, p S = 1 := (sectorMass_sum X).trans Xtr
  have hw : ∀ S, (ω S).PosSemidef := normBlock_psd Xp
  have hw1 : ∀ S, (ω S).trace.re = 1 := fun S => by
    change (normBlock X S).trace.re = 1
    rw [normBlock_trace Xp S,Complex.one_re]
  have hmain := mixture_converse p hp hp1 ω hw hw1
  have hrec := receiver_entropy_upper Xp
  let E : Matrix (ι → PlatypusChannel.E) (ι → PlatypusChannel.E) ℂ := environment ca X
  let ep := (environment_psd Xp).isHermitian
  have he : Matrix.submatrix E environmentEquiv environmentEquiv = mixture p ω := environment_mixture Xp
  let eh := (environment_psd Xp).submatrix environmentEquiv |>.isHermitian
  have hh := entropy_reindex ep environmentEquiv eh
  have hh' := PlatypusOneSiteBudget.entropy_congr eh (mixture_psd p hp ω hw).isHermitian he
  rw [← hh', hh] at hmain
  unfold coherentNats
  change matEntropy (receiver_psd Xp).isHermitian - matEntropy ep ≤ _
  linarith

theorem coherentNats_optimizer :
    coherentNats (optimizer ι) = (Fintype.card ι : ℝ) * Real.log phi :=
  product_optimal_value (ι := ι)

noncomputable def q (m : ℕ) : ℝ := sSup (Set.range (coherentBits (ι := Fin m)))

theorem phi_log_bits_pos_base : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Exact maximum, not merely an upper bound or a supremum inferred from samples. -/
theorem max_coherent_bits (m : ℕ) :
    IsGreatest (Set.range (coherentBits (ι := Fin m))) ((m : ℝ) * (Real.log phi / Real.log 2)) := by
  refine ⟨⟨optimizer (Fin m),?_⟩,?_⟩
  · unfold coherentBits
    rw [coherentNats_optimizer,Fintype.card_fin,mul_div_assoc]
  · rintro x ⟨ρ,rfl⟩
    unfold coherentBits
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by simpa only [Fintype.card_fin] using coherentNats_upper ρ)
      phi_log_bits_pos_base.le

theorem all_uses (m : ℕ) : q m = (m : ℝ) * (Real.log phi / Real.log 2) :=
  (max_coherent_bits m).csSup_eq

/-- Regularized coherent information as the supremum over positive block lengths. -/
noncomputable def regularizedBits : ℝ := sSup
  (Set.range (fun m : ℕ => q (m+1) / ((m : ℝ)+1)))

theorem regularized_value : regularizedBits = Real.log phi / Real.log 2 := by
  have he (m : ℕ) : q (m+1) / ((m : ℝ)+1) = Real.log phi / Real.log 2 := by
    rw [all_uses,Nat.cast_add,Nat.cast_one,mul_comm (((m : ℝ)+1)),mul_div_cancel_right₀]
    positivity
  unfold regularizedBits
  refine IsGreatest.csSup_eq ⟨⟨0,he 0⟩,?_⟩
  rintro x ⟨m,rfl⟩
  exact (he m).le

#print axioms all_uses
#print axioms regularized_value
end PlatypusCapacity
