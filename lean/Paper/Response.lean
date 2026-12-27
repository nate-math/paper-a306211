module

public import Paper.Balance

@[expose] public section

/-! The first correction to the odd-letter frequencies. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def response (w : ℝ) := (1-w)/(1+ρ*w)
def lag (t p : ℝ) (h : ℕ) :=
  p*response (wt t)*wt t^h+(1-p)*response (wt (t/2))*wt (t/2)^h

theorem response_mem {w : ℝ} (hw : w ∈ Icc (1/2:ℝ) (9/10)) :
    response w ∈ Icc (0:ℝ) 1 := by
  have h : 0 < w := by linarith [hw.1]
  have hp := mul_pos rho_pos h
  exact ⟨div_nonneg (by linarith [hw.2]) (by linarith), (div_le_one
    (by linarith : 0 < 1+ρ*w)).mpr (by linarith)⟩

theorem response_cont {w : ℝ} (hw : 0 < w) : ContinuousAt response w := by
  have hr := rho_pos
  exact (continuousAt_const.sub continuousAt_id).div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by
      change 1+ρ*w ≠ 0; positivity)

theorem response_eq {w : ℝ} (hw : 0 < w) (h : ℕ) :
    response w*w^h + ρ*(response w*w^(h+1)) = w^h-w^(h+1) := by
  have hr := rho_pos
  rw [pow_succ,response]
  field_simp

theorem lag_eq (t p : ℝ) (h : ℕ) :
    lag t p h + ρ * lag t p (h+1) =
      (p*wt t^h+(1-p)*wt (t/2)^h) - (p*wt t^(h+1)+(1-p)*wt (t/2)^(h+1)) := by
  unfold lag
  linear_combination p * response_eq (w:=wt t) wt_pos h +
    (1-p) * response_eq (w:=wt (t/2)) wt_pos h

theorem response_shrinks {w : ℝ} (hw : w ∈ Icc (1/2:ℝ) (9/10)) (h : ℕ) :
    response w*w^h ∈ Icc (0:ℝ) 1 := by
  have hp : 0 ≤ w := by linarith [hw.1]
  exact ⟨mul_nonneg (response_mem hw).1 (by positivity),
    (mul_le_of_le_one_right (response_mem hw).1 (pow_le_one₀ hp (by linarith [hw.2]))).trans
      (response_mem hw).2⟩

theorem mix_mem {p a b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : p*a+(1-p)*b ∈ Icc (0:ℝ) 1 := by
  have h := sub_nonneg.mpr hp.2
  exact ⟨add_nonneg (mul_nonneg hp.1 ha.1) (mul_nonneg h hb.1),
    by linarith [mul_le_of_le_one_right hp.1 ha.2,mul_le_of_le_one_right h hb.2]⟩

theorem F_mono : Monotone F := by
  intro i j h
  rw [←Fstar_full,←Fstar_full]
  exact counts_mono 5 (L_strict.monotone h)

theorem contracting_tail {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hstep : ∀ h, Tendsto (fun i => u h i+ρ*u (h+1) i) atTop (𝓝 0))
    (hbound : ∀ h, ∀ᶠ i in atTop, |u h i| ≤ C) (h : ℕ) :
    Tendsto (u h) atTop (𝓝 0) := by
  have ht (d : ℕ) : Tendsto (fun i => u h i-(-ρ)^d*u (h+d) i) atTop (𝓝 0) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have he := ih.add ((hstep (h+d)).const_mul ((-ρ)^d))
      rw [mul_zero,add_zero] at he
      exact he.congr fun i => by rw [pow_succ,←Nat.add_assoc]; ring
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).mul_const C
  rw [zero_mul] at he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [(Metric.tendsto_nhds.mp (ht d)) (ε/2) (half_pos hε),hbound (h+d)] with i hi hi'
  have hk : |(-ρ)^d*u (h+d) i| < ε/2 := by
    rw [abs_mul,abs_pow,abs_neg,abs_of_pos rho_pos]
    exact (mul_le_mul_of_nonneg_left hi' (pow_nonneg rho_pos.le _)).trans_lt hd
  rw [Real.dist_eq,sub_zero,abs_lt] at hi ⊢
  rw [abs_lt] at hk
  constructor <;> linarith

variable {n k : ℕ → ℕ} {t p : ℝ}

theorem Regime.lag_mem (g : Regime n k t p) (h : ℕ) :
    lag t p h ∈ Icc (0:ℝ) 1 := by
  rw [lag,mul_assoc,mul_assoc (1-p)]
  exact mix_mem g.portion (response_shrinks g.w₁ h) (response_shrinks g.w₂ h)

theorem Regime.gap_limit (g : Regime n k t p) (h : ℕ) :
    Tendsto (fun i => gap (n i-h)/F (n i)) atTop (𝓝 (lag t p h)) := by
  let u := fun h i => gap (n i-h)/F (n i) - lag t p h
  have hstep (j : ℕ) : Tendsto (fun i => u j i+ρ*u (j+1) i) atTop (𝓝 0) := by
    have hj := top_rewind g.gen (j+1)
    have he := (((drag_small.comp hj).mul (g.back (j+1))).add
      ((g.back j).sub (g.back (j+1)))).sub_const (lag t p j+ρ*lag t p (j+1))
    rw [zero_mul,zero_add,lag_eq,sub_self] at he
    refine he.congr' ?_
    filter_upwards [hj.eventually F_positive,g.gen.eventually (eventually_ge_atTop (j+1))]
      with i hi hn
    simp only [Function.comp_apply,u]
    rw [div_mul_div_cancel₀ hi.ne',drag,show n i-(j+1)+1=n i-j by omega]
    linear_combination lag_eq t p j
  have hbound (j : ℕ) : ∀ᶠ i in atTop, |u j i| ≤ 6001 := by
    filter_upwards [(top_rewind g.gen j).eventually balance_eventually,g.gen.eventually F_positive]
      with i hb hf
    have hg : |gap (n i-j)| ≤ 6000*F (n i-j) := (hb 0 (Nat.zero_le _) _ (List.prefix_refl _)).1
    have hl := F_mono (Nat.sub_le (n i) j)
    have hc := g.lag_mem j
    unfold u
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos hf,abs_of_nonneg hc.1]
    have : |gap (n i-j)|/F (n i) ≤ 6000 := (div_le_iff₀ hf).mpr (by linarith)
    linarith [hc.2]
  have he := (contracting_tail hstep hbound h).add_const (lag t p h)
  rw [zero_add] at he
  exact he.congr fun i => sub_add_cancel _ _

end RunAppend
