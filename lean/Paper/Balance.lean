module

public import Paper.Ratios

@[expose] public section

noncomputable section Balance

/-! An additive statistic controlling both odd-letter discrepancies.
Its recursion contracts along the stack, including for cut prefixes. -/

open Real Filter Topology
open scoped goldenRatio
namespace RunAppend

def sizeR (x : Word) : ℝ := x.length
def amount (a : ℕ) (x : Word) : ℝ := x.count a
def imbalance (x : Word) := ρ/2 * sizeR x - amount 3 x - amount 5 x
def budget (n : ℕ) := ((n:ℝ)+6)^4

structure Statistic (S : Word → ℝ) : Prop where
  append : ∀ x y, S (x ++ y) = S x + S y
  bound : ∀ x, |S x| ≤ 3 * sizeR x

theorem size_nn (x : Word) : 0 ≤ sizeR x := Nat.cast_nonneg _
theorem amount_nn (a : ℕ) (x : Word) : 0 ≤ amount a x := Nat.cast_nonneg _
theorem amount_le (a : ℕ) (x : Word) : amount a x ≤ sizeR x :=
  Nat.cast_le.mpr List.count_le_length

theorem size_append (x y : Word) : sizeR (x ++ y) = sizeR x + sizeR y := by
  simp [sizeR]

theorem size_stat : Statistic sizeR :=
  ⟨size_append,fun x => by rw [abs_of_nonneg (size_nn _)]; linarith [size_nn x]⟩

theorem amount_stat (a : ℕ) : Statistic (amount a) :=
  ⟨by intros; simp [amount],fun x => by rw [abs_of_nonneg (amount_nn _ _)]
                                        linarith [size_nn x,amount_le a x]⟩

theorem imbalance_stat : Statistic imbalance := by
  constructor
  · intro x y
    rw [imbalance,imbalance,imbalance,size_append,(amount_stat _).append,(amount_stat _).append]
    ring
  · intro x
    have hn := size_nn x
    rw [imbalance,abs_le]
    constructor <;> nlinarith [amount_nn 3 x,amount_nn 5 x,amount_le 3 x,amount_le 5 x,
      rho_pos,rho_lt]

theorem amount_W (a n : ℕ) : amount a (W n) = (countAt a n:ℝ) := by
  simp [countAt,cnt,amount]

theorem amount_five (n : ℕ) : amount 5 (W n) = F n := amount_W _ _
theorem amount_prefix (a N : ℕ) : amount a (initial N) = counts a N := rfl

theorem Statistic.nil {S : Word → ℝ} (h : Statistic S) : S [] = 0 := by
  have := h.append [] []
  rw [List.nil_append] at this
  linarith

theorem Statistic.patch {S : Word → ℝ} (h : Statistic S) {u v : Word} (he : Patch u v) :
    |S u - S v| ≤ 18 := by
  obtain ⟨x,a,b,y,rfl,rfl,hl⟩ := he
  have hl' : sizeR a + sizeR b ≤ 6 := by unfold sizeR; exact_mod_cast hl
  simp only [h.append]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.bound a),abs_le.mp (h.bound b)]

theorem Statistic.short {S : Word → ℝ} (h : Statistic S) {u v : Word} (he : u <+: v)
    (hv : v.length ≤ u.length+5) : |S v-S u| ≤ 15 := by
  obtain ⟨t,rfl⟩ := he
  rw [List.length_append] at hv
  have ht : sizeR t ≤ 5 := Nat.cast_le.mpr (by omega : t.length ≤ 5) |>.trans_eq (by norm_num)
  rw [h.append,add_sub_cancel_left]
  linarith [h.bound t]

theorem budget_min (n : ℕ) : 1 ≤ budget n := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem even_prefix_bound {n j z : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n) (hz : z ∈ [2,4])
    {u : Word} (hu : u <+: layer n j) : amount z u ≤ 100*budget n := by
  unfold amount budget
  exact_mod_cast (prefix_count hu z).trans (layer_even hn hd hz)

theorem bonds_bound {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n)
    {u : Word} (hu : u <+: layer n j) : (bonds u:ℝ) ≤ 100*budget n := by
  have he := (prefix_bonds hu).trans (bonds_layer hn hd)
  refine le_trans (by exact_mod_cast he : (bonds u:ℝ) ≤ 100*(n:ℝ)^2) ?_
  have hv : (n:ℝ)^2 ≤ ((n:ℝ)+6)^2 := by gcongr; linarith
  exact mul_le_mul_of_nonneg_left (hv.trans (pow_le_pow_right₀
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by decide : 2 ≤ 4))) (by norm_num)

theorem balance_eq {s v : Word} (h : Grouped s v) (hs : valid s = true)
    (hv : valid v = true) :
    2*(imbalance s + ρ*imbalance v - ρ*amount 5 v) =
      sizeR v - 2*(marks s:ℝ) + 2*(amount 2 s+amount 4 s) +
        ρ*(amount 2 v+3*amount 4 v) := by
  have h₁ : (marks s:ℝ) = amount 2 s + amount 3 s + amount 4 s + amount 5 s := by
    unfold amount; exact_mod_cast (digit_stats hs).2.1
  have h₂ : sizeR s = sizeR v + amount 2 v + 2*amount 3 v + 3*amount 4 v + 4*amount 5 v := by
    unfold sizeR amount
    exact_mod_cast h.total.trans (digit_stats hv).2.2
  rw [imbalance,imbalance,h₁,h₂]
  have he : ρ^2+ρ=1 := q_rho
  linear_combination sizeR v * he

theorem balance_bound {n j : ℕ} (hn : 12 ≤ n) (hd : j < height n)
    {s v : Word} (hs : s <+: layer n j) (hv : v <+: layer n (j+1)) (hg : Grouped s v) :
    |imbalance s + ρ*imbalance v - ρ*amount 5 v| ≤ 500*budget n := by
  have hr := R_runs s
  rw [hg.eq_R] at hr
  have h₁ : 2*(marks s:ℝ) ≤ sizeR v + (bonds s:ℝ) + 1 := by unfold sizeR; exact_mod_cast hr.1
  have h₂ : sizeR v ≤ 2*(marks s:ℝ)+1 := by unfold sizeR; exact_mod_cast hr.2
  have he := balance_eq hg (prefix_valid hs (layer_valid hn hd.le))
    (prefix_valid hv (layer_valid hn hd))
  have h₃ : ρ*(amount 2 v+3*amount 4 v) ≤ 400*budget n := by
    apply le_trans (mul_le_of_le_one_left
      (add_nonneg (amount_nn _ _) (mul_nonneg (by norm_num) (amount_nn _ _))) rho_lt.le)
    linarith [even_prefix_bound hn hd (z:=2) (by decide) hv,
      even_prefix_bound hn hd (z:=4) (by decide) hv]
  have h₄ := mul_nonneg rho_pos.le
    (add_nonneg (amount_nn 2 v) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (amount_nn 4 v)))
  rw [abs_le]
  constructor <;> linarith [even_prefix_bound hn hd.le (z:=2) (by decide) hs,
    even_prefix_bound hn hd.le (z:=4) (by decide) hs,amount_nn 2 s,amount_nn 4 s,
    bonds_bound hn hd.le hs,budget_min n]

def capF (n : ℕ) := F (n+6)+(J n 0:ℝ)

theorem capF_nn (n : ℕ) : 0 ≤ capF n := add_nonneg (F_nn _) (Nat.cast_nonneg _)

theorem capF_bound {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n)
    {u : Word} (hu : u <+: layer n j) : amount 5 u ≤ capF n := by
  rw [capF,←amount_five]
  unfold amount
  exact_mod_cast (prefix_count hu 5).trans (count5_layer hn hd)

theorem balance_prefix {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n)
    {u : Word} (hu : u <+: layer n j) :
    |imbalance u| ≤ 3000*budget n + 3*capF n := by
  have hh (d : ℕ) (j : ℕ) (he : height n = j+d) {u : Word} (hu : u <+: layer n j) :
      |imbalance u| ≤ 3000*budget n + 3*capF n := by
    induction d generalizing u j with
    | zero =>
      rw [←show height n = j from he] at hu
      have hl : sizeR u ≤ 26 := by
        unfold sizeR
        exact_mod_cast hu.length_le.trans (leaf_size hn)
      linarith [imbalance_stat.bound u,capF_nn n,budget_min n]
    | succ d ih =>
      have hj : j < height n := by omega
      obtain ⟨s,v,hs,hl,hv,hg⟩ := layer_project hn hj hu
      have hv₁ := abs_le.mp (ih (j+1) (by omega) hv)
      have hv₂ := capF_bound hn hj hv
      have hh := abs_le.mp (balance_bound hn hj (hs.trans hu) hv hg)
      have hh' := abs_le.mp (imbalance_stat.short hs hl)
      have hu₁ : |ρ*imbalance v| ≤ 0.62*(3000*budget n+3*capF n) := by
        rw [abs_mul,abs_of_pos rho_pos]
        exact mul_le_mul (by linarith [rho_bounds.2]) (abs_le.mpr hv₁) (abs_nonneg _) (by norm_num)
      have hu₂ := mul_nonneg rho_pos.le (amount_nn 5 v)
      have hu₃ := (mul_le_of_le_one_left (amount_nn 5 v) rho_lt.le).trans hv₂
      rw [abs_le] at hu₁ ⊢
      constructor <;> linarith [budget_min n,capF_nn n]
  exact hh (height n-j) j (by omega) hu

theorem F_six : ∀ᶠ n in atTop, F (n+6) ≤ 729*F n := by
  have he (j : ℕ) : ∀ᶠ n in atTop, F (n+j) ≤ 3^j * F n := by
    induction j with
    | zero => simp
    | succ j ih =>
      filter_upwards [ih,(tendsto_add_atTop_nat j).eventually F_step_bound] with n hn hh
      rw [←Nat.add_assoc,pow_succ']
      linarith
  simpa only [show (3:ℝ)^6 = 729 by norm_num] using he 6

theorem F_budget : ∀ᶠ n in atTop, budget n ≤ F n := by
  filter_upwards [poly_F (6^4) 4] with n hn
  refine le_trans ?_ hn
  rw [←mul_pow,budget]
  gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem capF_eventually : ∀ᶠ n in atTop, capF n ≤ 731*F n := by
  filter_upwards [F_six,eventually_ge_atTop 14,poly_F 1700 5] with n h hn hp
  have h₁ : 1700*(n:ℝ)^5 ≤ F n := le_trans (by gcongr; linarith) hp
  unfold capF
  linarith [abs_le.mp (five_abs hn)]

theorem balance_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ height n, ∀ u : Word, u <+: layer n j →
      |imbalance u| ≤ 6000*F n ∧ |amount 5 u| ≤ 6000*F n := by
  filter_upwards [capF_eventually,F_budget,eventually_ge_atTop 12] with n ha hb hn
  intro j hj u hu
  rw [abs_of_nonneg (amount_nn 5 _)]
  constructor <;> linarith [balance_prefix hn hj hu,capF_bound hn hj hu,F_nn n]

def gap (n : ℕ) := imbalance (W n)
def drag (n : ℕ) := gap (n+1) + ρ*gap n - (F (n+1)-F n)

theorem drag_bound {n : ℕ} (hn : 12 ≤ n) : |drag n| ≤ 1000*budget n := by
  have hd : 0 < height n := by linarith [height_ge n]
  have hg := R_grouped (layer n 0)
  rw [layer_step] at hg
  have he := balance_bound hn hd (List.prefix_refl _) (List.prefix_refl _) hg
  have hr : ρ*drag n = imbalance (layer n 0) + ρ*imbalance (layer n 1) - ρ*amount 5 (layer n 1) := by
    rw [drag,gap,gap,←amount_five,←amount_five,W_pos_step (n:=n) (by omega),
      imbalance_stat.append,(amount_stat 5).append]
    change _ = imbalance (W n) + ρ*imbalance (R (W n)) - ρ*amount 5 (R (W n))
    have eq : ρ^2+ρ=1 := q_rho
    linear_combination imbalance (W n) * eq
  rw [←hr,abs_mul,abs_of_pos rho_pos] at he
  nlinarith [rho_bounds.1,abs_nonneg (drag n)]

theorem drag_small : Tendsto (fun n => drag n/F n) atTop (𝓝 0) := by
  have he := (poly_div_F 4).const_mul (1000*6^4)
  rw [mul_zero] at he
  refine approach_zero ?_ he
  filter_upwards [F_positive,eventually_ge_atTop 12] with n hp hn
  rw [abs_div,abs_of_pos hp,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (drag_bound hn).trans ?_
  rw [mul_assoc,←mul_pow,budget]
  gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n]

end RunAppend

end Balance

noncomputable section Response

/-! The first correction to the odd-letter frequencies. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Response
