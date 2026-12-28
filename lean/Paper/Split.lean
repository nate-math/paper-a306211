module

public import Paper.Ratios

@[expose] public section

/-! Continuous distribution functions for a fixed golden split of the
interval and an independently chosen split of its mass. -/

open Real Filter Topology Set
noncomputable section
namespace RunAppend

def unitClip (x : ℝ) := min 1 (max 0 x)
def side (w : ℝ) := max w (1-w)
def prob (w : ℝ) : Prop := w ∈ Ioo (0:ℝ) 1

def drawing (w : ℝ) : ℕ → ℝ → ℝ
  | 0, x => unitClip x
  | d+1, x => if x ≤ ρ then w*drawing w d (x/ρ)
      else w+(1-w)*drawing w d ((x-ρ)/q)

def law (w x : ℝ) := limUnder atTop (fun d => drawing w d x)

variable {w x y : ℝ}
theorem rho_prob : prob ρ := ⟨rho_pos,rho_lt⟩
theorem wt_prob {t : ℝ} (ht : 1 < t) : prob (wt t) :=
  ⟨wt_pos,sub_lt_self _ (lt_min (one_div_pos.mpr (by linarith)) (by norm_num))⟩
theorem prob_of_mem (hw : w ∈ Icc (1/2:ℝ) (9/10)) : prob w :=
  ⟨by linarith [hw.1],by linarith [hw.2]⟩

theorem side_prob (hw : prob w) : prob (side w) :=
  ⟨hw.1.trans_le (le_max_left _ _),max_lt hw.2 (sub_lt_self _ hw.1)⟩

theorem side_small (hw : prob w) : Tendsto (fun d : ℕ => side w^d) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (side_prob hw).1.le (side_prob hw).2

theorem clip_eq (hx : x ∈ Icc (0:ℝ) 1) : unitClip x = x := by
  rw [unitClip,max_eq_right hx.1,min_eq_right hx.2]

theorem drawing_lo (w : ℝ) (d : ℕ) (hx : x ≤ 0) : drawing w d x = 0 := by
  induction d generalizing x with
  | zero => simp [drawing,unitClip,max_eq_left hx]
  | succ d ih =>
    rw [drawing,ite_eq_left (hx.trans rho_pos.le),ih (div_nonpos_of_nonpos_of_nonneg hx rho_pos.le),
      mul_zero]

theorem drawing_hi (w : ℝ) (d : ℕ) (hx : 1 ≤ x) : drawing w d x = 1 := by
  induction d generalizing x with
  | zero => simp [drawing,unitClip,max_eq_right (zero_le_one.trans hx),min_eq_left hx]
  | succ d ih =>
    rw [drawing,ite_eq_right (not_le.mpr (rho_lt.trans_le hx)),
      ih ((one_le_div q_pos).mpr (by linarith [rho_q]))]; ring

theorem drawing_mem (hw : prob w) (d : ℕ) (x : ℝ) : drawing w d x ∈ Icc (0:ℝ) 1 := by
  induction d generalizing x with
  | zero => exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  | succ d ih =>
    rw [drawing]
    split
    · have h := ih (x/ρ)
      exact ⟨mul_nonneg hw.1.le h.1,(mul_le_of_le_one_right hw.1.le h.2).trans hw.2.le⟩
    · have h := ih ((x-ρ)/q)
      have hp := sub_nonneg.mpr hw.2.le
      exact ⟨add_nonneg hw.1.le (mul_nonneg hp h.1),by linarith [mul_le_of_le_one_right hp h.2]⟩

theorem drawing_cont (w : ℝ) (d : ℕ) : Continuous (drawing w d) := by
  induction d with
  | zero => exact continuous_const.min (continuous_const.max continuous_id)
  | succ d ih =>
    simp only [show drawing w (d+1) = fun x => if x ≤ ρ then w*drawing w d (x/ρ)
        else w+(1-w)*drawing w d ((x-ρ)/q) by funext; rw [drawing]]
    apply Continuous.if_le _ _ continuous_id continuous_const
    · intro x he
      change x = ρ at he
      rw [he,div_self rho_pos.ne',sub_self,zero_div,drawing_lo w d le_rfl,drawing_hi w d le_rfl]
      ring
    · exact continuous_const.mul (ih.comp (continuous_id.div_const _))
    · exact continuous_const.add (continuous_const.mul (ih.comp
        ((continuous_id.sub continuous_const).div_const _)))

theorem drawing_mono (hw : prob w) (d : ℕ) : Monotone (drawing w d) := by
  induction d with
  | zero => exact monotone_const.min (monotone_const.max monotone_id)
  | succ d ih =>
    intro x y h
    rw [drawing,drawing]
    have hh := sub_nonneg.mpr hw.2.le
    by_cases hy : y ≤ ρ
    · rw [ite_eq_left hy,ite_eq_left (h.trans hy)]
      exact mul_le_mul_of_nonneg_left (ih (div_le_div_of_nonneg_right h rho_pos.le)) hw.1.le
    rw [ite_eq_right hy]
    split
    · exact (mul_le_of_le_one_right hw.1.le (drawing_mem hw d _).2).trans
        (le_add_of_nonneg_right (mul_nonneg hh (drawing_mem hw d _).1))
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (ih
        (div_le_div_of_nonneg_right (sub_le_sub_right h ρ) q_pos.le)) hh) _

theorem drawing_delta (hw : prob w) {a d : ℕ} (hd : d ≤ a) (x : ℝ) :
    |drawing w a x-drawing w d x| ≤ side w^d := by
  induction d generalizing x a with
  | zero =>
    rw [pow_zero,abs_le]
    have h := drawing_mem hw a x
    have h' := drawing_mem hw 0 x
    constructor <;> linarith [h.1,h.2,h'.1,h'.2]
  | succ d ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [drawing,drawing,pow_succ']
      split
      · rw [←mul_sub,abs_mul,abs_of_pos hw.1]
        exact mul_le_mul (le_max_left _ _) (ih (by omega : d ≤ a) _) (abs_nonneg _) (side_prob hw).1.le
      · rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hw.2)]
        exact mul_le_mul (le_max_right _ _) (ih (by omega : d ≤ a) _) (abs_nonneg _) (side_prob hw).1.le

theorem law_limit (hw : prob w) (x : ℝ) :
    Tendsto (fun d => drawing w d x) atTop (𝓝 (law w x)) := by
  have hh : CauchySeq (fun d => drawing w d x) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨d,hd⟩ := ((side_small hw).eventually (gt_mem_nhds hε)).exists
    exact ⟨d,fun a ha => by rw [Real.dist_eq]; exact (drawing_delta hw ha x).trans_lt hd⟩
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hh)

theorem law_bound (hw : prob w) (d : ℕ) (x : ℝ) :
    |law w x-drawing w d x| ≤ side w^d :=
  le_of_tendsto (((law_limit hw x).sub_const (drawing w d x)).abs)
    ((eventually_ge_atTop d).mono fun _ hd => drawing_delta hw hd x)

theorem law_cont (hw : prob w) : Continuous (law w) := by
  have he : TendstoUniformly (drawing w) (law w) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [(side_small hw).eventually (gt_mem_nhds hε)] with d hd
    intro x
    rw [Real.dist_eq]; exact (law_bound hw d x).trans_lt hd
  exact he.continuous (Eventually.of_forall (drawing_cont w)).frequently

theorem law_mono (hw : prob w) : Monotone (law w) := fun x y h =>
  le_of_tendsto_of_tendsto' (law_limit hw x) (law_limit hw y) (fun i => drawing_mono hw i h)

theorem law_mem (hw : prob w) (x : ℝ) : law w x ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (law_limit hw x) (Eventually.of_forall fun i => drawing_mem hw i x)

theorem law_lo (hw : prob w) (hx : x ≤ 0) : law w x = 0 :=
  tendsto_nhds_unique (law_limit hw x) (tendsto_const_nhds.congr fun i => (drawing_lo w i hx).symm)

theorem law_hi (hw : prob w) (hx : 1 ≤ x) : law w x = 1 :=
  tendsto_nhds_unique (law_limit hw x) (tendsto_const_nhds.congr fun i => (drawing_hi w i hx).symm)

theorem law_left (hw : prob w) (hx : x ≤ ρ) : law w x = w*law w (x/ρ) := by
  apply tendsto_nhds_unique ((law_limit hw x).comp (tendsto_add_atTop_nat 1))
  refine ((law_limit hw (x/ρ)).const_mul w).congr fun i => ?_
  simp only [Function.comp_apply,drawing,ite_eq_left hx]

theorem law_mid (hw : prob w) : law w ρ = w := by
  rw [law_left hw le_rfl,div_self rho_pos.ne',law_hi hw le_rfl,mul_one]

theorem law_right (hw : prob w) (hx : ρ ≤ x) : law w x = w+(1-w)*law w ((x-ρ)/q) := by
  rcases hx.eq_or_lt with he|he
  · subst x; rw [law_mid hw,sub_self,zero_div,law_lo hw le_rfl,mul_zero,add_zero]
  apply tendsto_nhds_unique ((law_limit hw x).comp (tendsto_add_atTop_nat 1))
  refine (((law_limit hw ((x-ρ)/q)).const_mul (1-w)).const_add w).congr fun i => ?_
  simp only [Function.comp_apply,drawing,ite_eq_right (not_le.mpr he)]

theorem law_l (hw : prob w) (hx : x ≤ 1) : law w (ρ*x) = w*law w x := by
  rw [law_left hw (mul_le_of_le_one_right rho_pos.le hx),mul_div_cancel_left₀ _ rho_pos.ne']

theorem law_r (hw : prob w) (hx : 0 ≤ x) : law w (ρ+q*x) = w+(1-w)*law w x := by
  rw [law_right hw (le_add_of_nonneg_right (mul_nonneg q_pos.le hx)),add_sub_cancel_left,
    mul_div_cancel_left₀ _ q_pos.ne']

theorem left_mem (hx : x ∈ Icc (0:ℝ) 1) (h : x ≤ ρ) : x/ρ ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hx.1 rho_pos.le,(div_le_one rho_pos).mpr h⟩

theorem right_mem (hx : x ∈ Icc (0:ℝ) 1) (h : ρ ≤ x) : (x-ρ)/q ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr h) q_pos.le,(div_le_one q_pos).mpr (by linarith [rho_q,hx.2])⟩

theorem law_center (hx : x ∈ Icc (0:ℝ) 1) : law ρ x = x := by
  have hh (d : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : drawing ρ d x = x := by
    induction d generalizing x with
    | zero => exact clip_eq hx
    | succ d ih =>
      rw [drawing]
      split
      · rename_i h
        rw [ih _ (left_mem hx h),mul_div_cancel₀ _ rho_pos.ne']
      · rename_i h
        rw [ih _ (right_mem hx (le_of_not_ge h)),show 1-ρ=q by linarith [q_rho],
          mul_div_cancel₀ _ q_pos.ne',add_sub_cancel]
  exact tendsto_nhds_unique (law_limit rho_prob x)
    (tendsto_const_nhds.congr fun d => (hh d x hx).symm)

theorem drawing_weights {v : ℝ} (hw : prob w) (hv : prob v) (d : ℕ) (x : ℝ) :
    |drawing w d x-drawing v d x| ≤ |w-v|/(1-side w) := by
  have hp := sub_pos.mpr (side_prob hw).2
  have hh : |w-v|+side w*(|w-v|/(1-side w)) = |w-v|/(1-side w) := by
    field_simp; ring
  induction d generalizing x with
  | zero => rw [drawing,drawing,sub_self,abs_zero]; positivity
  | succ d ih =>
    rw [drawing,drawing,←hh]
    split
    · let y := x/ρ
      have h := drawing_mem hv d y
      rw [show w*drawing w d y-v*drawing v d y =
        (w-v)*drawing v d y+w*(drawing w d y-drawing v d y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos hw.1,abs_of_nonneg h.1]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h.2)
        (mul_le_mul (le_max_left _ _) (ih y) (abs_nonneg _) (side_prob hw).1.le)
    · let y := (x-ρ)/q
      have h := drawing_mem hv d y
      rw [show w+(1-w)*drawing w d y-(v+(1-v)*drawing v d y) =
        (w-v)*(1-drawing v d y)+(1-w)*(drawing w d y-drawing v d y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hw.2),abs_of_nonneg (sub_nonneg.mpr h.2)]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (by linarith [h.1]))
        (mul_le_mul (le_max_right _ _) (ih y) (abs_nonneg _) (side_prob hw).1.le)

theorem law_weights {v : ℝ} (hw : prob w) (hv : prob v) (x : ℝ) :
    |law w x-law v x| ≤ |w-v|/(1-side w) :=
  le_of_tendsto (((law_limit hw x).sub (law_limit hv x)).abs)
    (Eventually.of_forall fun d => drawing_weights hw hv d x)

theorem law_tendsto {u z : ℕ → ℝ} (hw : prob w)
    (hu : Tendsto u atTop (𝓝 w)) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => law (u i) (z i)) atTop (𝓝 (law w x)) := by
  have hh := (hu.const_sub w).abs.div_const (1-side w)
  rw [sub_self,abs_zero,zero_div] at hh
  refine approach ?_ hh ((law_cont hw).continuousAt.tendsto.comp hz)
  filter_upwards [hu.eventually (Ioo_mem_nhds hw.1 hw.2)] with i hi
  rw [abs_sub_comm]; exact law_weights hw hi _

theorem law_pos (hw : prob w) (hx : 0 < x) : 0 < law w x := by
  have he (d : ℕ) : 0 < law w (ρ^d) := by
    induction d with
    | zero => rw [pow_zero,law_hi hw le_rfl]; norm_num
    | succ d ih =>
      rw [pow_succ',law_l hw (pow_le_one₀ rho_pos.le rho_lt.le)]
      exact mul_pos hw.1 ih
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).eventually
    (ge_mem_nhds hx)).exists
  exact (he d).trans_le (law_mono hw hd)

theorem law_strict (hw : prob w) : StrictMonoOn (law w) (Icc (0:ℝ) 1) := by
  have hh (d : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
      (hd : ρ^d < y-x) : law w x < law w y := by
    induction d generalizing x y with
    | zero => rw [pow_zero] at hd; linarith [hx.1,hy.2]
    | succ d ih =>
      rw [pow_succ] at hd
      have hxy : x < y := by linarith [mul_pos (pow_pos rho_pos d) rho_pos]
      by_cases h : y ≤ ρ
      · have h' := hxy.le.trans h
        rw [law_left hw h',law_left hw h]
        apply mul_lt_mul_of_pos_left _ hw.1
        exact ih (left_mem hx h') (left_mem hy h) (by rw [←sub_div]; exact (lt_div_iff₀ rho_pos).mpr hd)
      by_cases h' : ρ ≤ x
      · rw [law_right hw h',law_right hw (le_of_not_ge h)]
        apply add_lt_add_right
        apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hw.2)
        refine ih (right_mem hx h') (right_mem hy (le_of_not_ge h)) ?_
        rw [←sub_div,sub_sub_sub_cancel_right,lt_div_iff₀ q_pos]
        exact (mul_le_mul_of_nonneg_left (by linarith [rho_bounds.1,q_bounds.2] : q ≤ ρ)
          (pow_pos rho_pos d).le).trans_lt hd
      have h₁ := law_mono hw (le_of_not_ge h')
      rw [law_mid hw] at h₁
      rw [law_right hw (le_of_not_ge h)]
      exact h₁.trans_lt (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hw.2)
        (law_pos hw (div_pos (sub_pos.mpr (lt_of_not_ge h)) q_pos))))
  intro x hx y hy h
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).eventually
    (gt_mem_nhds (sub_pos.mpr h))).exists
  exact hh d hx hy hd

theorem law_unique (hw : prob w) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, f (ρ*x) = w*f x)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, f (ρ+q*x) = w+(1-w)*f x)
    (hx : x ∈ Icc (0:ℝ) 1) : f x = law w x := by
  have he (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |f x-law w x| ≤ side w^d := by
    induction d generalizing x with
    | zero =>
      rw [pow_zero,abs_le]
      exact ⟨by linarith [(hf x hx).1,(law_mem hw x).2],
        by linarith [(hf x hx).2,(law_mem hw x).1]⟩
    | succ d ih =>
      rw [pow_succ']
      rcases le_total x ρ with h|h
      · have ht := hl _ (left_mem hx h)
        rw [mul_div_cancel₀ _ rho_pos.ne'] at ht
        rw [ht,law_left hw h,←mul_sub,abs_mul,abs_of_pos hw.1]
        exact mul_le_mul (le_max_left _ _) (ih (left_mem hx h)) (abs_nonneg _) (side_prob hw).1.le
      · have ht := hr _ (right_mem hx h)
        rw [mul_div_cancel₀ _ q_pos.ne',add_sub_cancel] at ht
        rw [ht,law_right hw h,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hw.2)]
        exact mul_le_mul (le_max_right _ _) (ih (right_mem hx h)) (abs_nonneg _) (side_prob hw).1.le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto (side_small hw)
    (Eventually.of_forall fun d => he d hx)))

end RunAppend
