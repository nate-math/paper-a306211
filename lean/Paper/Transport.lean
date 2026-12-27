module

public import Paper.Work
public import Paper.PairStep
public import Paper.Extrema

@[expose] public section

/-! Window discrepancies on all row prefixes, transported first through
the deep rows and then through the six remaining levels. -/
open Real Filter Topology
noncomputable section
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
