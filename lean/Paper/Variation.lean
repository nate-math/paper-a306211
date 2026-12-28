module

public import Paper.Transport
public import Paper.Uniform

@[expose] public section

/-! Total variation as a supremum over events. The estimates apply to
all prefixes, with the number of valid, overlapping starts as denominator. -/
open Real Filter Topology Finset
noncomputable section
namespace RunAppend

def TV (N s : ℕ) :=
  ⨆ A : Set Word, |empirical s A (initial N) - fibLaw s A|

theorem event_range (N s : ℕ) (A : Set Word) :
    |empirical s A (initial N) - fibLaw s A| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [empirical_mem s A (initial N),fibLaw_mem s A]

theorem TV_event (N s : ℕ) (A : Set Word) :
    |empirical s A (initial N) - fibLaw s A| ≤ TV N s :=
  le_ciSup (f:=fun A => |empirical s A (initial N) - fibLaw s A|)
    ⟨1,by rintro _ ⟨B,rfl⟩; exact event_range N s B⟩ A

theorem TV_mem (N s : ℕ) : 0 ≤ TV N s ∧ TV N s ≤ 1 :=
  ⟨(abs_nonneg _).trans (TV_event N s ∅),ciSup_le (event_range N s)⟩

def fromFive : Set Word := {x | x.head? = some 5}

theorem five_starts {s : ℕ} (hs : 0 < s) (x : Word) :
    startsIn s fromFive x x.length = amount 5 x := by
  induction x with
  | nil => simp [startsIn,amount]
  | cons a x ih =>
    rw [startsIn,List.length_cons,sum_range_succ']
    unfold startsIn window at ih
    simp only [window,List.drop_succ_cons,List.drop_zero,ih]
    by_cases ha : a=5
    · rw [test_true _ (by simp [fromFive,List.head?_take,hs.ne',ha])]
      simp [amount,ha]
    · rw [test_false _ (by simp [fromFive,List.head?_take,hs.ne',ha])]
      simp [amount,ha]

theorem fromFive_zero {s : ℕ} (hs : 0 < s) : fibLaw s fromFive = 0 := by
  have he (h : ℕ) : padded s fromFive (Gword h) = 0 := by
    let g := Gword h
    have h₁ : startsIn s fromFive (g++guardWord s) (g++guardWord s).length = 0 := by
      rw [five_starts hs,amount,List.count_eq_zero_of_not_mem]
      · simp
      · simp only [List.mem_append,not_or]
        constructor
        · intro hh; have := fibBlock_odd h true 5 hh; omega
        · intro hh; have := fibBlock_odd (baseIndex s) true 5 hh; omega
    refine le_antisymm ?_ (read_mem _ _ _ _).1
    refine le_trans ?_ h₁.le
    exact sum_le_sum_of_subset_of_nonneg
      (range_mono (by simp [g])) (fun _ _ _ => (test_mem _ _).1)
  simp [fibLaw,guardWord,he]

theorem TV_lower {s N : ℕ} (hs : 0 < s) (hf : 2*s ≤ Fstar N) :
    Fstar N/(2*N) ≤ TV N s := by
  have hl : 2*s ≤ N := by exact_mod_cast (hf.trans (counts_le 5 N))
  have hp : (0:ℝ) < samples s (initial N) := by
    apply Nat.cast_pos.mpr; rw [samples,initial_length]; omega
  have hm : (samples s (initial N):ℝ) ≤ N := by
    apply Nat.cast_le.mpr; rw [samples,initial_length]; omega
  have hb := (reads_bounds hs fromFive (initial N) []).2
  rw [reads,List.append_nil,five_starts hs,amount_prefix] at hb
  have he := TV_event N s fromFive
  rw [fromFive_zero hs,sub_zero,abs_of_nonneg (empirical_mem _ _ _).1,empirical] at he
  refine le_trans ?_ he
  have hN : (0:ℝ) < N := hp.trans_le hm
  rw [div_le_div_iff₀ (by positivity) hp]
  refine le_trans (mul_le_mul_of_nonneg_left hm (counts_nn 5 N)) ?_
  change Fstar N ≤ _ at hb
  linarith [mul_le_mul_of_nonneg_right hb hN.le,mul_le_mul_of_nonneg_right hf hN.le]

theorem TV_cost {s N : ℕ} (hs : 0 < s) (hN : 2*s ≤ N) (hn : 12 ≤ loc N) :
    TV N s ≤ 4*allowance s (loc N) 0*s/N := by
  refine ciSup_le fun A => ?_
  refine (empirical_error hs A (x:=initial N) (by rwa [initial_length])).trans ?_
  rw [sizeR,initial_length]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [initial_windows hs A hn (loc_upper N),
    mul_le_mul_of_nonneg_right (allowance_min s (loc N) 0) (Nat.cast_nonneg (α:=ℝ) s)]

theorem TV_relative :
    ∀ᶠ N in atTop, ∀ s : ℕ, 0 < s → 2*s ≤ N →
      TV N s ≤ 36000*s*(baseIndex s+5:ℝ)*Fstar N/N := by
  filter_upwards [loc_top.eventually (eventually_ge_atTop 12),
    loc_top.eventually allowance_relative,prefix_F_bounds] with N hn ha hf
  intro s hs hN
  refine (TV_cost hs hN hn).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hh := (ha s).trans (mul_le_mul_of_nonneg_left hf.2 (by positivity))
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) s)]

theorem fixed_windows {s : ℕ} (hs : 0 < s) :
    ∀ᶠ N in atTop, Fstar N/(2*N) ≤ TV N s ∧
      TV N s ≤ 36000*s*(baseIndex s+5:ℝ)*Fstar N/N := by
  filter_upwards [TV_relative,Fstar_top.eventually (eventually_ge_atTop (2*(s:ℝ))),
    eventually_ge_atTop (2*s)] with N hu hl hN
  exact ⟨TV_lower hs hl,hu s hs hN⟩

theorem base_log (s : ℕ) : baseIndex s ≤ 2*Nat.log 2 s := by
  have hh (j : ℕ) : 2^(j+1) ≤ (Gword (2*j)).length := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.mul_succ,Gword_step,List.length_append,pow_succ 2 (j+1)]
      have : (Gword (2*j)).length ≤ (Gword (2*j+1)).length :=
        (Gword_prefix (Nat.le_succ (2*j))).length_le
      omega
  exact Nat.find_min' (base_exists s)
    ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le.trans (hh _))

theorem uniform_windows :
    ∀ᶠ N in atTop, ∀ s : ℕ, 0 < s → s ≤ N →
      TV N s ≤ min 1 (66000000*s/√(timeN N)) := by
  filter_upwards [loc_top.eventually (eventually_ge_atTop 12),
    loc_top.eventually allowance_uniform,phase_part,
    time_loc.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 4)),
    time_top.eventually (eventually_gt_atTop 0)] with N hn ha hp hh ht
  intro s hs hsN
  have hl : (0:ℝ) < loc N := Nat.cast_pos.mpr (by omega)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hl' : √(timeN N) ≤ 2*√(loc N:ℝ) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt hl.le]
    exact ⟨by positivity,by linarith [(div_le_iff₀ hl).mp hh]⟩
  refine le_min (TV_mem N s).2 ((le_div_iff₀ (sqrt_pos.mpr ht)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left hl' (TV_mem N s).1).trans ?_
  by_cases h : 2*s ≤ N
  · have h₂ : lengthR (loc N) ≤ 2*N := by
      linarith [(le_div_iff₀ (L_pos (by omega : 0 < loc N))).mp hp.1]
    have hc := mul_le_mul_of_nonneg_right (TV_cost hs h hn) (by positivity : (0:ℝ) ≤ 2*√(loc N:ℝ))
    apply hc.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hN]
    linarith [mul_le_mul_of_nonneg_right (ha s) (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) s),mul_pos hN (Nat.cast_pos.mpr hs : (0:ℝ) < s)]
  · have hn' : (loc N:ℝ) ≤ N := Nat.cast_le.mpr (loc_iff.mpr (generation_length N))
    have hh' : (N:ℝ) < 2*s := by exact_mod_cast (by omega : N < 2*s)
    have ht' : √(loc N:ℝ) ≤ N := sqrt_le_iff.mpr ⟨hN.le,hn'.trans (le_self_pow₀
      (by exact_mod_cast (by omega : 1 ≤ N)) (by decide))⟩
    linarith [mul_le_mul_of_nonneg_right (TV_mem N s).2 (sqrt_nonneg (loc N:ℝ)),
      Nat.cast_nonneg (α:=ℝ) s]

theorem growing_windows {s : ℕ → ℕ} (hs : ∀ᶠ N in atTop, 0 < s N ∧ s N ≤ N)
    (h : Tendsto (fun N => (s N:ℝ)/√(timeN N)) atTop (𝓝 0)) :
    Tendsto (fun N => TV N (s N)) atTop (𝓝 0) := by
  have he := h.const_mul 66000000
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun N => (TV_mem N _).1) ?_
  filter_upwards [uniform_windows,hs] with N hu hN
  rw [←mul_div_assoc]
  exact (hu _ hN.1 hN.2).trans (min_le_right _ _)

end RunAppend
