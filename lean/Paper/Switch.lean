module

public import Paper.BinAsym

@[expose] public section

/-! The logarithmic displacement of the exchange of dominant scales.
The relative estimate holds in the larger window d = o(√m). -/

open Real Filter Topology
noncomputable section
namespace RunAppend

def switchR := (crossing-1)/(crossing-2)
def switchU := 1/(crossing-1)
def switchT := (1-2*switchU)/(1-switchU)
def switchD := exp (prefactor (crossing-1)) * (crossing-2) / switchT
def displacement (n k : ℕ) := (n:ℝ)-crossing*2^k-k-3
def switchV (n k : ℕ) := displacement n k + log ((2:ℝ)^k)/(2*log (2/switchR))
def switchRatio (n k : ℕ) := 2*switchD*(switchR/2)^switchV n k

theorem switchR_bounds : 1 < switchR ∧ switchR < 2 := by
  have h : 0 < crossing-2 := by linarith [crossing_bounds.1]
  rw [switchR,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith [crossing_bounds.1]

theorem switchU_bounds : 0 < switchU ∧ switchU < 1/2 := by
  have h : 0 < crossing-1 := by linarith [crossing_bounds.1]
  exact ⟨one_div_pos.mpr h,(div_lt_iff₀ h).mpr (by linarith [crossing_bounds.1])⟩

theorem switchT_pos : 0 < switchT :=
  div_pos (by linarith [switchU_bounds.2]) (by linarith [switchU_bounds.2])

theorem switchD_pos : 0 < switchD :=
  div_pos (mul_pos (exp_pos _) (by linarith [crossing_bounds.1])) switchT_pos

theorem switchRatio_pos (n k : ℕ) : 0 < switchRatio n k :=
  mul_pos (mul_pos (by norm_num) switchD_pos)
    (rpow_pos_of_pos (by linarith [switchR_bounds.1]) _)

theorem switch_log (n k : ℕ) :
    log (switchRatio n k) =
      log 2 + prefactor (crossing-1) + log (crossing-2) - log switchT +
        displacement n k * (log (crossing-1)-log (crossing-1-1)-log 2) -
        log ((2:ℝ)^k)/2 := by
  have h : 0 < crossing-2 := by linarith [crossing_bounds.1]
  have h' : 0 < crossing-1 := by linarith
  have hr := zero_lt_one.trans switchR_bounds.1
  have hl : 0 < log (2/switchR) := log_pos ((one_lt_div hr).mpr switchR_bounds.2)
  have he : log (switchR/2) = -log (2/switchR) := by rw [←Real.log_inv,inv_div]
  rw [switchRatio,Real.log_mul (mul_pos (by norm_num) switchD_pos).ne'
    (rpow_pos_of_pos (by positivity : 0 < switchR/2) _).ne',
    log_mul (by norm_num) switchD_pos.ne',log_rpow (by positivity),he,
    switchV,add_mul,show log ((2:ℝ)^k)/(2*log (2/switchR)) * -log (2/switchR) =
      -log ((2:ℝ)^k)/2 by field_simp,log_div (by norm_num) hr.ne',switchR,
    log_div h'.ne' h.ne',switchD,log_div (by positivity) switchT_pos.ne',
    log_mul (exp_pos _).ne' h.ne',log_exp,show crossing-1-1=crossing-2 by ring]
  ring

theorem disp_birth {n k : ℕ} (h : birth k ≤ n) :
    ((n-birth k:ℕ):ℝ) = (2:ℝ)^k*(crossing-1) + displacement n k := by
  rw [Nat.cast_sub h,birth,displacement]
  push_cast; ring

theorem disp_next {n k : ℕ} (h : birth (k+1) ≤ n) :
    ((n-birth (k+1):ℕ):ℝ) = (2:ℝ)^k*(crossing-2) + displacement n k - 1 := by
  rw [Nat.cast_sub h,birth,displacement]
  push_cast
  rw [pow_succ]; ring

variable {n k : ℕ → ℕ}

theorem switch_phase (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => displacement (n i) (k i)/√((2:ℝ)^k i)) atTop (𝓝 0)) :
    Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 crossing) := by
  have he := ((hd.div_atTop (root_top.comp hk)).add ((shift_dyadic 3).comp hk)).add_const crossing
  rw [zero_add,zero_add] at he
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,displacement,phaseX]
  rw [div_div,Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

theorem switch_choose (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => displacement (n i) (k i)/√((2:ℝ)^k i)) atTop (𝓝 0)) :
    Tendsto (fun i => log ((n i-birth (k i)).choose (2^k i):ℝ) -
      ((2:ℝ)^k i*((crossing-2)*log 2)+
        displacement (n i) (k i)*(log (crossing-1)-log (crossing-1-1))-
        log ((2:ℝ)^k i)/2)) atTop (𝓝 (prefactor (crossing-1))) := by
  have hx := switch_phase hk hd
  have ht : 1 < crossing := by linarith [crossing_bounds.1]
  have hm : Tendsto (fun i => (2:ℕ)^k i) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
    push_cast; exact dyadic_top.comp hk
  have hu := phase_born hk ht hx
  have hr : Tendsto (fun i => ((n i-birth (k i):ℕ):ℝ)/((2^k i:ℕ):ℝ))
      atTop (𝓝 (crossing-1)) := by
    push_cast; exact phase_birth hk ht hx
  have he : entropy (crossing-1) = (crossing-2)*log 2 := by
    rw [entropy,show crossing-1-1=crossing-2 by ring,crossing_formula]
  refine (choose_centered hm (by linarith [crossing_bounds.1]) hr ?_).congr' ?_
  · refine hd.congr' ?_
    filter_upwards [hu] with i hi
    push_cast
    rw [disp_birth hi.le]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  · filter_upwards [hu] with i hi
    push_cast
    rw [disp_birth hi.le,he]
    ring

theorem switch_limit (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => displacement (n i) (k i)/√((2:ℝ)^k i)) atTop (𝓝 0)) :
    Tendsto (fun i => (scaleB (n i) (k i)/scaleB (n i) (k i+1))/switchRatio (n i) (k i))
      atTop (𝓝 1) := by
  have hx := switch_phase hk hd
  have ht : 1 < crossing := by linarith [crossing_bounds.1]
  have ht' : 1 < crossing/2 := by linarith [crossing_bounds.1]
  have hk' : Tendsto (fun i => k i+1) atTop atTop := (tendsto_add_atTop_nat 1).comp hk
  have hm : Tendsto (fun i => (2:ℕ)^k i) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
    push_cast; exact dyadic_top.comp hk
  have hr : Tendsto (fun i => ((n i-birth (k i):ℕ):ℝ)/((2^k i:ℕ):ℝ))
      atTop (𝓝 (crossing-1)) := by
    push_cast; exact phase_birth hk ht hx
  have hu : 1/2 < 1/(crossing/2-1) := by
    rw [lt_div_iff₀ (by linarith : 0 < crossing/2-1)]
    linarith [crossing_bounds.2]
  have he := (part_end_limit (birth_top hk ht hx) (cutoff_limit hk ht hx) switchU_bounds.2).log
    switchT_pos.ne'
  have hf := (part_full_limit (birth_top hk' ht' (phase_half hx))
    (cutoff_limit hk' ht' (phase_half hx)) hu).log one_ne_zero
  have ha := (move_limit hm hr (by linarith [crossing_bounds.1])).log
    (by linarith [crossing_bounds.1])
  have hb := (((switch_choose hk hd).sub (tendsto_const_nhds (x:=prefactor (crossing-1)))).add
    (ha.sub (tendsto_const_nhds (x:=log (crossing-1-1))))).sub
    ((he.sub (tendsto_const_nhds (x:=log switchT))).add hf)
  change Tendsto _ _ (𝓝 (_ + _ - (log switchT - log switchT + log 1))) at hb
  rw [sub_self,sub_self,sub_self,log_one,zero_add,sub_zero] at hb
  have hc : Tendsto (fun i => log ((scaleB (n i) (k i)/scaleB (n i) (k i+1)) /
      switchRatio (n i) (k i))) atTop (𝓝 0) := by
    refine hb.congr' ?_
    filter_upwards [phase_born hk' ht' (phase_half hx),hm.eventually (eventually_gt_atTop 0),
      hr.eventually (lt_mem_nhds (by linarith [crossing_bounds.1] : 2 < crossing-1))] with i hi hp hv
    have hb' : 2*2^k i < n i-birth (k i) := by
      exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < ((2^k i:ℕ):ℝ))).mp hv
    have h₁ : (0:ℝ) < (n i-birth (k i)).choose (2^k i) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h₂ : (0:ℝ) < (n i-birth (k i)).choose (2^k i+1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [log_div (div_pos (scaleB_pos _ _) (scaleB_pos _ _)).ne' (switchRatio_pos _ _).ne',
      log_div (scaleB_pos _ _).ne' (scaleB_pos _ _).ne',switch_log,scale_partial,scale_partial,
      log_div h₂.ne' h₁.ne',log_div h₂.ne' (partial_pos _ _).ne',
      log_div (partial_pos _ _).ne' (by positivity),Real.log_pow 2 (n i-birth (k i+1)),
      disp_next hi.le,show crossing-1-1=crossing-2 by ring]
    ring
  have hh := Real.continuous_exp.continuousAt.tendsto.comp hc
  rw [exp_zero] at hh
  exact hh.congr fun i => exp_log (div_pos
    (div_pos (scaleB_pos _ _) (scaleB_pos _ _)) (switchRatio_pos _ _))

end RunAppend
