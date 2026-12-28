module

public import Paper.FibLaw
public import Paper.PairStep

@[expose] public section

noncomputable section Work

/-! Weighted counts along a column of the corrected array. -/
open Real Filter Topology Finset
namespace RunAppend

def workload (s n j h : ℕ) := ∑ i ∈ range (n+1), fade s (h+i)*(J n (j+i):ℝ)

theorem work_nn (s n j h : ℕ) : 0 ≤ workload s n j h :=
  sum_nonneg fun _ _ => mul_nonneg (fade_pos _ _).le (Nat.cast_nonneg _)

theorem work_deeper {n : ℕ} (hn : 12 ≤ n) (s j h : ℕ) :
    workload s n j h = fade s h * J n j + workload s n (j+1) (h+1) := by
  unfold workload
  rw [sum_range_succ',sum_range_succ (n:=n) (f:=fun i => fade s (h+1+i)*(J n (j+1+i):ℝ))]
  rw [cutoff_zero hn (by omega : n ≤ j+1+n),Nat.cast_zero,mul_zero]
  simp only [add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show h+(i+1)=h+1+i by omega,show j+(i+1)=j+1+i by omega]

theorem work_top {n : ℕ} (hn : 12 ≤ n) (s j : ℕ) : (J n j:ℝ) ≤ workload s n j 0 := by
  rw [work_deeper hn,fade,Nat.zero_sub,pow_zero,one_mul]
  exact le_add_of_nonneg_right (work_nn _ _ _ _)

theorem work_step {n : ℕ} (hn : 12 ≤ n) (s j h : ℕ) :
    workload s n j h + workload s n (j+1) h ≤ workload s (n+1) j h := by
  unfold workload
  rw [sum_range_succ (n:=n+1),←sum_add_distrib]
  refine (sum_le_sum ?_).trans (le_add_of_nonneg_right
    (mul_nonneg (fade_pos _ _).le (Nat.cast_nonneg _)))
  intro i _
  rw [←mul_add,←Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (fade_pos _ _).le
  rw [J_step hn,show j+1+i=j+i+1 by omega]
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

def reservoir (s h : ℕ) := ((baseIndex s+1-h:ℕ):ℝ) + 3*fade s h

theorem reservoir_nn (s h : ℕ) : 0 ≤ reservoir s h :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (fade_pos _ _).le)

theorem reserve_step (s h : ℕ) :
    fade s h + reservoir s (h+1) ≤ reservoir s h := by
  by_cases he : h < baseIndex s+1
  · rw [reservoir,reservoir,fade,fade,Nat.sub_eq_zero_of_le he.le,
      Nat.sub_eq_zero_of_le (by omega : h+1 ≤ baseIndex s+1),show baseIndex s+1-h=baseIndex s+1-(h+1)+1 by omega,
      Nat.cast_succ]
    simp; linarith
  · have hf : fade s (h+1) = fade s h*ρ := by
      rw [fade,fade,show h+1-(baseIndex s+1)=h-(baseIndex s+1)+1 by omega,pow_succ]
    rw [reservoir,reservoir,Nat.sub_eq_zero_of_le (by omega : baseIndex s+1 ≤ h+1),
      Nat.sub_eq_zero_of_le (by omega : baseIndex s+1 ≤ h),hf]
    push_cast
    nlinarith [fade_pos s h,rho_bounds.2]

theorem fade_sum (s m h : ℕ) : ∑ i ∈ range m, fade s (h+i) ≤ reservoir s h := by
  induction m generalizing h with
  | zero => simpa using reservoir_nn s h
  | succ m ih =>
    rw [sum_range_succ',Nat.add_zero,add_comm]
    refine le_trans ?_ (reserve_step s h)
    apply add_le_add_right
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (h+1)

theorem work_relative (s n j : ℕ) :
    workload s n j 0 ≤ (baseIndex s+4:ℝ) * J n j := by
  calc
    _ ≤ ∑ i ∈ range (n+1), fade s (0+i)*(J n j:ℝ) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (J_mono n (Nat.le_add_right _ i)))
        (fade_pos _ _).le
    _ ≤ _ := by
      rw [←sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      refine (fade_sum _ _ _).trans_eq ?_
      rw [reservoir,fade,Nat.zero_sub,Nat.sub_zero,pow_zero,Nat.cast_succ]; ring

def allowance (s n j : ℕ) :=
  1000*(((n+8).choose (7-j):ℝ) + workload s n j 0) - 100

theorem allowance_min (s n j : ℕ) : 900 ≤ allowance s n j := by
  have hp : (1:ℝ) ≤ (n+8).choose (7-j) := by
    exact_mod_cast (Nat.choose_pos (by omega : 7-j ≤ n+8))
  unfold allowance
  linarith [work_nn s n j 0]

theorem allowance_step {n j : ℕ} (hn : 12 ≤ n) (hj : j < 6) (s : ℕ) :
    allowance s n j + allowance s n (j+1) + 31 ≤ allowance s (n+1) j := by
  have hh : (n+1+8).choose (7-j) = (n+8).choose (7-(j+1))+(n+8).choose (7-j) := by
    have he := Nat.choose_succ_succ (n+8) (7-(j+1))
    rwa [show (n+8).succ=n+1+8 by omega,show (7-(j+1)).succ=7-j by omega] at he
  unfold allowance
  rw [hh,Nat.cast_add]
  linarith [work_step hn s j 0]

theorem allowance_six (s n : ℕ) : allowance s n 6 =
    1000*((n:ℝ)+8 + workload s n 6 0) - 100 := by
  rw [allowance,show 7-6=1 by rfl,Nat.choose_one_right]
  push_cast; rfl

theorem allowance_upper (s n : ℕ) :
    allowance s n 0 ≤ 1000*((8:ℝ)^7*((n:ℝ)+1)^7 + workload s n 0 0) := by
  rw [allowance,Nat.sub_zero]
  refine (sub_le_self _ (by norm_num : (0:ℝ) ≤ 100)).trans ?_
  gcongr
  rw [←mul_pow]
  have he : ((n+8).choose 7:ℝ) ≤ ((n:ℝ)+8)^7 := by
    exact_mod_cast Nat.choose_le_pow (n+8) 7
  exact he.trans (by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n])

end RunAppend

end Work

noncomputable section Transport

/-! Window discrepancies on all row prefixes, transported first through
the deep rows and then through the six remaining levels. -/
open Real Filter Topology
namespace RunAppend

variable {n j s : ℕ}

theorem rendered_deep (hs : 0 < s) (A : Set Word)
    (hn : 12 ≤ n) (hj : 6 ≤ j) (hd : j ≤ height n)
    (h : ℕ) {u : Word} (hu : u <+: layer n j) :
    |deviate s A (render h (pairs u))| ≤
      400*s*(((height n-j:ℕ):ℝ)+1+workload s n j h) := by
  have hpos : (0:ℝ) < s := by positivity
  suffices ∀ (d j : ℕ), 6 ≤ j → height n = j+d → ∀ h : ℕ, ∀ u : Word, u <+: layer n j →
      |deviate s A (render h (pairs u))| ≤ 400*s*((d:ℝ)+1+workload s n j h) from
    this _ j hj (by omega) h u hu
  intro d
  induction d with
  | zero =>
    intro j hj hd h u hu
    have hl := hu.length_le
    rw [←show height n = j from hd] at hl
    have hh : (pairs u).length ≤ 13 := by rw [pairs_length]; have := leaf_size hn; omega
    refine ((render_cost hs A h).linear (pairs u)).trans ?_
    have hf := fade_pos s h
    calc
      _ ≤ 2*(s:ℝ)*1*13 := by gcongr; exact fade_le _ _; exact_mod_cast hh
      _ ≤ _ := by push_cast; linarith [mul_nonneg hpos.le (work_nn s n j h)]
  | succ d ih =>
    intro j hj hd h u hu
    have hj' : j < height n := by omega
    obtain ⟨v,x,hv,_,h₁,h₂⟩ := coded_step hn hj hj' hu
    have ht := (J_mono n (by omega : j ≤ j+1))
    have hm : Edits (33+J n j) (pairs u) (substF (pairs v)) :=
      (h₂.symm.thenDo h₁).slack (by omega)
    have he := (render_cost hs A h).edits hm
    rw [render_step] at he
    have hb := ih (j+1) (by omega) (by omega) (h+1) v hv
    rw [work_deeper hn s j h,Nat.cast_succ]
    push_cast at he
    have hw := mul_le_of_le_one_right hpos.le (fade_le s h)
    have hJ := mul_nonneg (mul_nonneg hpos.le (fade_pos s h).le) (Nat.cast_nonneg (α:=ℝ) (J n j))
    rw [abs_le] at hb he ⊢
    constructor <;> linarith

theorem six_prefix (hs : 0 < s) (A : Set Word)
    (hn : 12 ≤ n) {u : Word} (hu : u <+: layer n 6) :
    |deviate s A u| ≤ allowance s n 6*s := by
  have hp : (0:ℝ) < s := by positivity
  have hd := height_ge n
  rcases hd.eq_or_lt with he|he
  · have hl : sizeR u ≤ 26 := by
      rw [he] at hu
      unfold sizeR; exact_mod_cast hu.length_le.trans (leaf_size hn)
    exact (deviate_le _ _ _).trans (hl.trans (le_trans
      (by norm_num : (26:ℝ) ≤ 900*1)
      (mul_le_mul (allowance_min _ _ _) (by exact_mod_cast hs) zero_le_one
        ((by norm_num : (0:ℝ) ≤ 900).trans (allowance_min _ _ _)))))
  obtain ⟨v,x,_,h₁,_,h₂⟩ := coded_step hn le_rfl he hu
  have ha := (deviate_cost hs A).edits h₁
  have hb := (render_cost hs A 0).edits h₂
  have hc := rendered_deep hs A hn le_rfl hd 0 hu
  rw [render_zero,render_zero,fade,Nat.zero_sub,pow_zero,mul_one] at hb
  rw [render_zero] at hc
  have hh : ((height n-6:ℕ):ℝ) ≤ n := by
    exact_mod_cast (by have := spine_le hn; have := spine_ge n; omega : height n-6 ≤ n)
  have hn' := mul_le_mul_of_nonneg_left hh hp.le
  have hi := mul_le_mul_of_nonneg_left (work_top hn s 6) hp.le
  have hj := mul_nonneg hp.le (work_nn s n 6 0)
  have hk := mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) n)
  rw [allowance_six]
  push_cast at ha hb
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

theorem base_row_bound (j : ℕ) : (layer 12 j).length ≤ 260 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [←layer_step]
    exact (R_length_bound _).trans ih

theorem shallow_prefix (hs : 0 < s) (A : Set Word)
    (hn : 12 ≤ n) (hj : j ≤ 6) {u : Word} (hu : u <+: layer n j) :
    |deviate s A u| ≤ allowance s n j*s := by
  have hp : (0:ℝ) < s := by positivity
  induction hn generalizing u j with
  | refl =>
    refine (deviate_le _ _ _).trans ?_
    have hh : sizeR u ≤ 260 := by
      unfold sizeR; exact_mod_cast hu.length_le.trans (base_row_bound j)
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    nlinarith [allowance_min s 12 j]
  | @step n hn ih =>
    change 12 ≤ n at hn
    rcases hj.eq_or_lt with he|he
    · subst j; exact six_prefix hs A (by omega) hu
    have hh := height_ge n
    have hq := (layer_fuses hn (j:=j) (by omega)).patch
    obtain ⟨v,hv,hp'⟩ := hq.prefix hu
    obtain ⟨a,b,ha,hb,he'⟩ : ∃ a b : Word, a <+: layer n j ∧ b <+: layer n (j+1) ∧ v=a++b := by
      rcases prefix_split hv with h|⟨b,hb,rfl⟩
      · exact ⟨v,[],h,List.nil_prefix,(List.append_nil _).symm⟩
      · exact ⟨_,_,List.prefix_refl _,hb,rfl⟩
    rw [he'] at hp'
    have ht := (deviate_cost hs A).join hp'.edits
    push_cast at ht
    change _ ≤ allowance s (n+1) j*s
    exact ht.trans (by linarith [ih hj ha,ih (by omega : j+1 ≤ 6) hb,
      mul_le_mul_of_nonneg_right (allowance_step hn he s) hp.le])

theorem initial_windows (hs : 0 < s) (A : Set Word) (hn : 12 ≤ n) {N : ℕ} (hN : N ≤ L n) :
    |deviate s A (initial N)| ≤ allowance s n 0*s := by
  rw [initial_at hN]
  exact shallow_prefix hs A hn (by decide : 0 ≤ 6) (List.take_prefix _ _)

end RunAppend

end Transport

noncomputable section Geometric

/-! An elementary way of summing the five-counts across all rows.
The coefficient 20 on six steps exceeds the length growth φ^6. -/
open Real Filter Topology Finset
open scoped goldenRatio
namespace RunAppend

theorem J_add_le {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    J n j + J n (j+1) ≤ J (n+1) j := by rw [J_step hn]; omega

theorem J_three {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    J n j+3*J n (j+1)+3*J n (j+2)+J n (j+3) ≤ J (n+3) j := by
  have ha := J_add_le hn j
  have hb := J_add_le hn (j+1)
  have hc := J_add_le hn (j+2)
  have hd := J_add_le (n:=n+1) (by omega) j
  have he := J_add_le (n:=n+1) (by omega) (j+1)
  have hf := J_add_le (n:=n+2) (by omega) j
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem J_six {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    20*J n (j+3) ≤ J (n+6) j := by
  have ha := J_three hn j
  have hb := J_three hn (j+1)
  have hc := J_three hn (j+2)
  have hd := J_three hn (j+3)
  have he := J_three (n:=n+3) (by omega) j
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem J_eventually : ∀ᶠ n in atTop, (J n 0:ℝ) ≤ 2*F n := by
  filter_upwards [eventually_ge_atTop 14,poly_F 1700 5] with n hn h
  have hh : 1700*(n:ℝ)^5 ≤ F n := le_trans (by gcongr; linarith) h
  linarith [abs_le.mp (five_abs hn)]

theorem length_six : ∀ᶠ n : ℕ in atTop, lengthR (n+6) ≤ 19*lengthR n := by
  have h (j : ℕ) : ∀ᶠ n : ℕ in atTop, lengthR (n+j) ≤ 1.63^j*lengthR n := by
    induction j with
    | zero => simp
    | succ j ih =>
      filter_upwards [ih,eventually_gt_atTop 0,
        (tendsto_add_atTop_nat j).eventually
          (length_ratio.eventually (ge_mem_nhds (by linarith [phi_bounds.2] : φ < 1.63)))]
        with n hi hn h
      have he := (div_le_iff₀ (L_pos (by omega : 0 < n+j))).mp h
      rw [←Nat.add_assoc,pow_succ']
      linarith
  filter_upwards [h 6] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (by norm_num) (L_nn _))

theorem J_geometric :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      √(n:ℝ)*(J n j:ℝ) ≤ 40*0.99^j*lengthR n := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (((J_eventually.and length_six).and fives_fraction_cap).and (eventually_ge_atTop 12))
  have hh (j n : ℕ) (hn : b ≤ n) :
      √(n:ℝ)*(J n j:ℝ) ≤ 40*0.99^j*lengthR n := by
    induction j using Nat.strong_induction_on generalizing n with
    | ind j ih =>
      obtain ⟨⟨⟨hu,hl⟩,hf⟩,ha⟩ := hb n hn
      by_cases hj : j < 3
      · have hz := mul_le_mul_of_nonneg_left
          ((Nat.cast_le.mpr (J_mono n (Nat.zero_le j))).trans hu) (sqrt_nonneg (n:ℝ))
        have hx : (36:ℝ) ≤ 40*0.99^j := by interval_cases j <;> norm_num
        linarith [mul_le_mul_of_nonneg_right hx (L_nn n)]
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
        rw [Nat.add_comm 3]
        have hy := ih d (by omega) (n+6) (by omega)
        have he : (20:ℝ)*J n (d+3) ≤ J (n+6) d := by exact_mod_cast J_six ha d
        have hx := mul_le_mul (show √(n:ℝ) ≤ √(↑(n+6:ℕ):ℝ) by gcongr; omega)
          he (by positivity) (by positivity)
        have hh := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 40*0.99^d by positivity)
        rw [pow_add]
        linarith [mul_nonneg (show (0:ℝ) ≤ 0.99^d by positivity) (L_nn n)]
  exact (eventually_ge_atTop b).mono fun n hn j => hh j n hn

theorem work_uniform : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
    √(n:ℝ)*workload s n 0 0 ≤ 4000*lengthR n := by
  filter_upwards [J_geometric] with n hn
  intro s
  rw [workload,mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), (40:ℝ)*0.99^j*lengthR n := by
      apply sum_le_sum
      intro j _
      rw [Nat.zero_add,mul_left_comm]
      exact (mul_le_of_le_one_left (by positivity) (fade_le _ _)).trans (hn j)
    _ ≤ _ := by
      rw [←sum_mul,←mul_sum]
      apply mul_le_mul_of_nonneg_right _ (L_nn _)
      rw [geom_sum_eq (by norm_num : (0.99:ℝ) ≠ 1)]
      have he : (0:ℝ) < 0.99^(n+1) := by positivity
      norm_num
      linarith

theorem allowance_relative : ∀ᶠ n in atTop, ∀ s,
    allowance s n 0 ≤ 3000*(baseIndex s+5:ℝ)*F n := by
  filter_upwards [J_eventually,poly_F (8^7) 7] with n hn hp
  intro s
  refine (allowance_upper _ _).trans ?_
  have hh := (work_relative s n 0).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  linarith [F_nn n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (baseIndex s)) (F_nn n)]

theorem allowance_uniform : ∀ᶠ n : ℕ in atTop, ∀ s,
    √(n:ℝ)*allowance s n 0 ≤ 4100000*lengthR n := by
  filter_upwards [work_uniform,poly_F (8^7) 7,fives_fraction_cap] with n hn hp hf
  intro s
  have h := mul_le_mul_of_nonneg_left (allowance_upper s n) (sqrt_nonneg (n:ℝ))
  linarith [hn s,mul_le_mul_of_nonneg_left hp (sqrt_nonneg (n:ℝ)),L_nn n]

end RunAppend

end Geometric
