module
public import PlatypusProductEntropy
public import PlatypusPhysicalDensity

@[expose] public section
namespace PlatypusPhysicalOptimizer
open Matrix Finset PlatypusPhysicalSectors PlatypusPhysicalDensity PlatypusProductEntropy
open PlatypusChannel PlatypusOptimizerSpectrum PlatypusDiagonalFunctional PlatypusTraceExpVariational
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def pIn (i : A) : ℝ := if i=0 then 1-v else if i=1 then v else 0
noncomputable def pRec (b : B) : ℝ := if b=2 then v else (1-v)/2
noncomputable def pEnv (e : E) : ℝ := if e=0 then (1+v)/2 else (1-v)/2

theorem v_lt_one : v < 1 := by
  unfold v
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  apply (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
  nlinarith

theorem pIn_nonneg (i : A) : 0 ≤ pIn i := by
  fin_cases i <;> simp [pIn, v_pos.le, sub_nonneg.mpr v_lt_one.le]

theorem pRec_pos (b : B) : 0 < pRec b := by
  fin_cases b <;> simp [pRec,v_pos,sub_pos.mpr v_lt_one]

theorem pEnv_pos (e : E) : 0 < pEnv e := by
  have h : 0 < 1+v := by linarith [v_pos]
  fin_cases e <;> simp [pEnv,h,sub_pos.mpr v_lt_one]

theorem pIn_sum : ∑ i : A, pIn i = 1 := by simp [pIn,Fin.sum_univ_succ]
theorem pRec_sum : ∑ b : B, pRec b = 1 := by simp [pRec,Fin.sum_univ_succ]; ring
theorem pEnv_sum : ∑ e : E, pEnv e = 1 := by simp [pEnv,Fin.sum_univ_succ]; ring

theorem pRec_local (b d : B) :
    (∑ i : A, receiverCoeff ca b d i i * (pIn i : ℂ)) =
      if b=d then (pRec b : ℂ) else 0 := by
  fin_cases b <;> fin_cases d <;>
    simp [receiverCoeff,pIn,pRec,amp,Fin.sum_univ_succ,ca_sq] <;> ring

theorem pEnv_local (b d : E) :
    (∑ i : A, environmentCoeff ca b d i i * (pIn i : ℂ)) =
      if b=d then (pEnv b : ℂ) else 0 := by
  fin_cases b <;> fin_cases d <;>
    simp [environmentCoeff,pIn,pEnv,amp,Fin.sum_univ_succ,ca_sq] <;> ring

noncomputable def optInput : Matrix (ι → A) (ι → A) ℂ := rd (productMass pIn)

omit [DecidableEq ι] in
theorem optInput_psd : (optInput (ι := ι)).PosSemidef := by
  unfold optInput rd
  apply Matrix.PosSemidef.diagonal
  intro x
  change (0 : ℂ) ≤ (productMass pIn x : ℂ)
  exact_mod_cast (show 0 ≤ productMass pIn x from Finset.prod_nonneg (fun i _ => pIn_nonneg (x i)))

theorem optInput_trace : (optInput (ι := ι)).trace = 1 := by
  unfold optInput rd
  rw [Matrix.trace_diagonal,← Complex.ofReal_sum,show (∑ x : ι → A, productMass pIn x) = 1 from by
    unfold productMass
    rw [← Fintype.prod_sum]
    simp [pIn_sum]]
  exact Complex.ofReal_one

theorem rec_optInput :
    (receiver ca (optInput (ι := ι)) : Matrix (ι → B) (ι → B) ℂ) = rd (productMass pRec) := by
  ext b b'
  unfold receiver optInput rd
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have h (x : ι → A) :
      (∏ k, receiverCoeff ca (b k) (b' k) (x k) (x k)) * (productMass pIn x : ℂ) =
        ∏ k, receiverCoeff ca (b k) (b' k) (x k) (x k) * (pIn (x k) : ℂ) := by
    unfold productMass
    rw [Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun k i => receiverCoeff ca (b k) (b' k) i i * (pIn i : ℂ))]
  simp_rw [pRec_local]
  by_cases he : b=b'
  · subst b'
    simp [productMass, Complex.ofReal_prod]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem env_optInput :
    (environment ca (optInput (ι := ι)) : Matrix (ι → E) (ι → E) ℂ) = rd (productMass pEnv) := by
  ext b b'
  unfold environment optInput rd
  simp only [Matrix.diagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have h (x : ι → A) :
      (∏ k, environmentCoeff ca (b k) (b' k) (x k) (x k)) * (productMass pIn x : ℂ) =
        ∏ k, environmentCoeff ca (b k) (b' k) (x k) (x k) * (pIn (x k) : ℂ) := by
    unfold productMass
    rw [Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun k i => environmentCoeff ca (b k) (b' k) i i * (pIn i : ℂ))]
  simp_rw [pEnv_local]
  by_cases he : b=b'
  · subst b'
    simp [productMass, Complex.ofReal_prod]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem product_optimal_value :
    matEntropy (receiver_psd (optInput_psd (ι := ι))).isHermitian -
        matEntropy (environment_psd (optInput_psd (ι := ι))).isHermitian =
      (Fintype.card ι : ℝ)*Real.log phi := by
  rw [PlatypusOneSiteBudget.entropy_congr _ (rd_herm (productMass pRec)) rec_optInput,
    PlatypusOneSiteBudget.entropy_congr _ (rd_herm (productMass pEnv)) env_optInput,
    product_diagonal_entropy pRec pRec_pos pRec_sum,
    product_diagonal_entropy pEnv pEnv_pos pEnv_sum, ← mul_sub]
  congr 1
  rw [diagonal_entropy,diagonal_entropy]
  have he := optimizer_entropy_difference
  unfold xlogx at he
  simpa [pRec,pEnv,Fin.sum_univ_succ,add_assoc,add_comm,add_left_comm,two_mul,sub_eq_add_neg] using he

#print axioms product_optimal_value
end PlatypusPhysicalOptimizer
