module

public import Paper.Response
public import Paper.Split

@[expose] public section

/-! Descendant rows in the binary expansion of one generation. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def block (n h j : ℕ) := layer (n-h) j
def branch (w : ℝ) (h j : ℕ) := w^(h-j)*(1-w)^j
def span (h j : ℕ) := branch ρ h j
def totalAt (u v a b : ℝ) (h j : ℕ) := a*branch u h j+b*branch v h j
def partialAt (u v a b : ℝ) (h j : ℕ) (x : ℝ) :=
  a*branch u h j * law u (x/span h j) + b*branch v h j * law v (x/span h j)

theorem height_top : Tendsto height atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop 12,eventually_ge_atTop (2*j+10)] with n hn h
  have hb := (clock hn).2.1
  have hv : epoch n < 2^epoch n := Nat.lt_two_pow_self
  have hs := spine_le hn
  have hl : spine n ≤ height n+5 := by unfold spine; cases band n <;> simp [slack]
  unfold birth at hb
  unfold epoch at *
  omega

theorem block_split (h j : ℕ) : ∀ᶠ n in atTop,
    Patch (block n h j) (block n (h+1) j ++ block n (h+1) (j+1)) := by
  have he : Tendsto (fun n : ℕ => n-(h+1)) atTop atTop := top_rewind tendsto_id _
  filter_upwards [he.eventually (eventually_ge_atTop 12),
    (height_top.comp he).eventually (eventually_gt_atTop j)] with n hn hd
  have hu := (layer_fuses hn hd).patch
  unfold block
  rwa [show n-(h+1)+1=n-h by omega] at hu

theorem branch_L (w : ℝ) {h j : ℕ} (hj : j ≤ h) :
    branch w (h+1) j = branch w h j*w := by
  rw [branch,branch,show h+1-j=h-j+1 by omega,pow_succ]; ring

theorem branch_R (w : ℝ) (h j : ℕ) :
    branch w (h+1) (j+1) = branch w h j*(1-w) := by
  rw [branch,branch,Nat.add_sub_add_right,pow_succ]; ring

theorem totalAt_step (u v a b : ℝ) {h j : ℕ} (hj : j ≤ h) :
    totalAt u v a b h j-totalAt u v a b (h+1) j = totalAt u v a b (h+1) (j+1) := by
  simp only [totalAt,branch_L _ hj,branch_R]
  ring

theorem branch_pos {w : ℝ} (hw : prob w) (h j : ℕ) : 0 < branch w h j :=
  mul_pos (pow_pos hw.1 _) (pow_pos (sub_pos.mpr hw.2) _)

theorem branch_bound {w : ℝ} (hw : w ∈ Icc (1/2:ℝ) (9/10)) {h j : ℕ} (hj : j ≤ h) :
    branch w h j ≤ (9/10)^h := by
  have hh := (prob_of_mem hw)
  refine (mul_le_mul (pow_le_pow_left₀ hh.1.le hw.2 (h-j))
    (pow_le_pow_left₀ (sub_nonneg.mpr hh.2.le) (by linarith [hw.1] : 1-w ≤ 9/10) j)
    (pow_nonneg (sub_nonneg.mpr hh.2.le) _) (by positivity)).trans_eq ?_
  rw [←pow_add,Nat.sub_add_cancel hj]

theorem span_pos (h j : ℕ) : 0 < span h j := branch_pos rho_prob _ _
theorem span_L {h j : ℕ} (hj : j ≤ h) : span (h+1) j = span h j*ρ := branch_L _ hj
theorem span_R (h j : ℕ) : span (h+1) (j+1) = span h j*q := by
  rw [span,span,branch_R,show 1-ρ=q by linarith [rho_q]]

theorem partialAt_L {u v x : ℝ} (hu : prob u) (hv : prob v) (a b : ℝ)
    {h j : ℕ} (hj : j ≤ h) (hx : x ≤ span (h+1) j) :
    partialAt u v a b h j x = partialAt u v a b (h+1) j x := by
  have ht : x/span h j ≤ ρ := (div_le_iff₀ (span_pos _ _)).mpr
    (by rw [span_L hj,mul_comm] at hx; exact hx)
  rw [partialAt,partialAt,law_left hu ht,law_left hv ht,branch_L u hj,branch_L v hj,span_L hj,
    div_div]
  ring

theorem partialAt_R {u v x : ℝ} (hu : prob u) (hv : prob v) (a b : ℝ)
    {h j : ℕ} (hj : j ≤ h) (hx : span (h+1) j ≤ x) :
    partialAt u v a b h j x = totalAt u v a b (h+1) j +
      partialAt u v a b (h+1) (j+1) (x-span (h+1) j) := by
  have ht : ρ ≤ x/span h j := (le_div_iff₀ (span_pos _ _)).mpr
    (by rw [span_L hj,mul_comm] at hx; exact hx)
  rw [partialAt,partialAt,totalAt,law_right hu ht,law_right hv ht,branch_L u hj,
    branch_L v hj,branch_R,branch_R,span_L hj,span_R,div_sub' (span_pos h j).ne',div_div]
  ring

theorem patch_limit {n : ℕ → ℕ} {x y : ℕ → Word} {Z : ℕ → ℝ} {S : Word → ℝ} {z : ℝ}
    (hn : Tendsto n atTop atTop) (hz : Tendsto Z atTop atTop) (hs : Statistic S)
    (h : ∀ᶠ i in atTop, Patch (x i) (y i))
    (hx : Tendsto (fun i => S (x i)/Z (n i)) atTop (𝓝 z)) :
    Tendsto (fun i => S (y i)/Z (n i)) atTop (𝓝 z) := by
  refine approach ?_ ((hz.comp hn).const_div_atTop 18) hx
  filter_upwards [h,(hz.comp hn).eventually (eventually_gt_atTop 0)] with i hi hp
  simp only [Function.comp_apply] at hp ⊢
  rw [abs_sub_comm,←sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (hs.patch hi) hp.le

variable {n : ℕ → ℕ} {u v a b : ℝ}

theorem block_limit {S : Word → ℝ} {Z : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hz : Tendsto Z atTop atTop) (hs : Statistic S)
    (h₀ : ∀ h : ℕ, Tendsto (fun i => S (W (n i-h))/Z (n i)) atTop (𝓝 (a*u^h+b*v^h)))
    {h j : ℕ} (hj : j ≤ h) :
    Tendsto (fun i => S (block (n i) h j)/Z (n i)) atTop (𝓝 (totalAt u v a b h j)) := by
  induction j generalizing h with
  | zero =>
    simpa only [block,layer,row,totalAt,branch,Nat.sub_zero,pow_zero,mul_one] using h₀ h
  | succ j ih =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    have hj' : j ≤ h := by omega
    have he := (patch_limit hn hz hs (hn.eventually (block_split h j)) (ih hj')).sub
      (ih (h:=h+1) (by omega))
    rw [totalAt_step _ _ _ _ hj'] at he
    exact he.congr fun i => by rw [hs.append,add_div,add_sub_cancel_left]

theorem length_back (hn : Tendsto n atTop atTop) (h : ℕ) :
    Tendsto (fun i => lengthR (n i-h)/lengthR (n i)) atTop (𝓝 (ρ^h)) := by
  induction h with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self (L_pos hi).ne').symm
  | succ h ih =>
    have hh := top_rewind hn (h+1)
    have he := ((length_ratio.comp hh).inv₀ goldenRatio_ne_zero).mul ih
    rw [pow_succ',ρ] at *
    refine he.congr' ?_
    filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
    have hp : 0 < n i-h := by omega
    simp only [Function.comp_apply,show n i-(h+1)+1=n i-h by omega,inv_div]
    exact div_mul_div_cancel₀ (L_pos hp).ne'

theorem block_size (hn : Tendsto n atTop atTop) {h j : ℕ} (hj : j ≤ h) :
    Tendsto (fun i => sizeR (block (n i) h j)/lengthR (n i)) atTop (𝓝 (span h j)) := by
  have he := block_limit (u:=ρ) (v:=ρ) (a:=1) (b:=0) hn lengthR_top size_stat
    (fun d => by rw [zero_mul,add_zero,one_mul]; exact length_back hn d) hj
  simpa only [span,totalAt,zero_mul,add_zero,one_mul] using he

end RunAppend
