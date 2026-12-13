module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
@[expose] public section
/-!
# Quantum capacity of the symmetric platypus channel

This is QIQCOP Zoo problem op_dfb4aa012543d43a. Take the qutrit-to-qutrit×qubit
isometry V with columns (|00⟩+|11⟩)/√2, |20⟩ and |21⟩. For every block
length m, optimize the receiver entropy minus the environment entropy,
in bits, over all complex positive semidefinite trace-one m-qutrit input
matrices. The result is m log₂(φ), where φ=(1+√5)/2, and its regularization by
the supremum over positive block sizes is log₂(φ). No assertion is made for
nonsymmetric parameters or for joint use with another channel.

The entropy is evaluated as −∑λ log λ over the Hermitian eigenvalues, with
the zero contribution set to zero by the product. The arbitrary default
on non-Hermitian matrices is never reached by the outputs on this domain.
-/

namespace SymmetricPlatypus
open Matrix Finset
open scoped ComplexOrder

abbrev Input (m : ℕ) := Fin m → Fin 3
abbrev Receive (m : ℕ) := Fin m → Fin 3
abbrev Environment (m : ℕ) := Fin m → Fin 2
abbrev Density (m : ℕ) :=
  {ρ : Matrix (Input m) (Input m) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

/-- Entries of the single-use Stinespring isometry, in output order B then E. -/
noncomputable def amplitude (b : Fin 3) (e : Fin 2) (x : Fin 3) : ℂ :=
  if x = 0 then
    if (b = 0 ∧ e = 0) ∨ (b = 1 ∧ e = 1) then (Real.sqrt 2 / 2 : ℝ) else 0
  else if b = 2 ∧ ((x = 1 ∧ e = 0) ∨ (x = 2 ∧ e = 1)) then 1 else 0

noncomputable def tensorIsometry (m : ℕ) :
    Matrix (Receive m × Environment m) (Input m) ℂ :=
  fun p x => ∏ k, amplitude (p.1 k) (p.2 k) (x k)

noncomputable def dilated {m : ℕ} (ρ : Matrix (Input m) (Input m) ℂ) :
    Matrix (Receive m × Environment m) (Receive m × Environment m) ℂ :=
  tensorIsometry m * ρ * (tensorIsometry m)ᴴ

noncomputable def outputB {m : ℕ} (ρ : Matrix (Input m) (Input m) ℂ) :
    Matrix (Receive m) (Receive m) ℂ :=
  ∑ e : Environment m, (dilated ρ).submatrix (fun b => (b,e)) (fun b => (b,e))

noncomputable def outputE {m : ℕ} (ρ : Matrix (Input m) (Input m) ℂ) :
    Matrix (Environment m) (Environment m) ℂ :=
  ∑ b : Receive m, (dilated ρ).submatrix (fun e => (b,e)) (fun e => (b,e))

noncomputable def entropy {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then -(∑ i, h.eigenvalues i * Real.log (h.eigenvalues i)) else 0

noncomputable def coherentInformation {m : ℕ} (ρ : Density m) : ℝ :=
    (entropy (outputB ρ.val) - entropy (outputE ρ.val)) / Real.log 2

noncomputable def q (m : ℕ) : ℝ := sSup (Set.range (coherentInformation (m := m)))

noncomputable def capacity : ℝ :=
  sSup (Set.range (fun m : ℕ => q (m+1) / ((m : ℝ)+1)))

noncomputable def logTwoPhi : ℝ := Real.log ((1 + Real.sqrt 5)/2) / Real.log 2

/-- The maximum exists and is exactly additive for every finite block length. -/
theorem max_coherent_information (m : ℕ) :
    IsGreatest (Set.range (coherentInformation (m := m))) ((m : ℝ) * logTwoPhi) := by
  sorry

/-- The regularized coherent information gives the Zoo's capacity value. -/
theorem quantum_capacity : capacity = logTwoPhi := by
  sorry

end SymmetricPlatypus
