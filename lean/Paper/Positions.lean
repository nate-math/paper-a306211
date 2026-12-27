module

public import Paper.Descent

@[expose] public section

/-! The limiting three position profiles for arbitrary cuts. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def part (N n : ℕ) : ℝ := (N:ℝ)/lengthR n
def excess (N : ℕ) := counts 1 N - (1-ρ/2)*N
def deficit (N : ℕ) := ρ/2*N - counts 3 N

def fiveLaw (t p x : ℝ) := p*law (wt t) x+(1-p)*law (wt (t/2)) x
def oneLaw (t p x : ℝ) := p*response (wt t)*law (wt t) x+
  (1-p)*response (wt (t/2))*law (wt (t/2)) x
def threeLaw (t p x : ℝ) := fiveLaw t p x + oneLaw t p x

variable {n k N : ℕ → ℕ} {S : Word → ℝ} {u v a b t p x : ℝ}

theorem ProfileAt.prefix (g : ProfileAt n S u v a b)
    (hc : ∀ᶠ i in atTop, N i ≤ L (n i))
    (hx : Tendsto (fun i => part (N i) (n i)) atTop (𝓝 x)) :
    Tendsto (fun i => S (initial (N i))/F (n i)) atTop (𝓝 (a*law u x+b*law v x)) := by
  have hz : ∀ᶠ i in atTop, initial (N i) <+: W (n i) := by
    filter_upwards [hc] with i hi
    rw [initial_at hi]; exact List.take_prefix _ _
  have hh : ∀ᶠ i in atTop, S (initial (N i))/F (n i) ∈ Icc (-6000:ℝ) 6000 := by
    filter_upwards [g.gen.eventually g.bound,g.gen.eventually F_positive,hz] with i hi hp hu
    have he := hi 0 (Nat.zero_le _) _ hu
    rw [mem_Icc,←abs_le,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact he
  refine by_subseq fun w hw => ?_
  obtain ⟨y,_,r,hr,hy⟩ := isCompact_Icc.tendsto_subseq' (hw.eventually hh).frequently
  have hv := hw.comp hr.tendsto_atTop
  have h : Inside (n ∘ w ∘ r) S 0 0 x y := by
    refine ⟨le_rfl,(initial ∘ N ∘ w ∘ r),hv.eventually hz,?_,hy⟩
    exact (hx.comp hv).congr fun i => by simp [Function.comp,part,sizeR,initial_length]
  refine ⟨r,hr.tendsto_atTop,?_⟩
  have he := h.exact (g.comp hv)
  simp only [partialAt,branch,span,pow_zero,Nat.sub_zero,mul_one,div_one] at he
  rw [←he]
  exact hy

theorem Regime.geometric (g : Regime n k t p) (h : ℕ) :
    ∃ f ≤ (9/10:ℝ)^h, Tendsto (fun i => F (n i-h)/F (n i)) atTop (𝓝 f) := by
  refine ⟨_,?_,g.back h⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wt_pos.le g.w₁.2 h) g.portion.1)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wt_pos.le g.w₂.2 h)
      (sub_nonneg.mpr g.portion.2))).trans_eq ?_
  ring

theorem Regime.count_profile (g : Regime n k t p) :
    ProfileAt n (amount 5) (wt t) (wt (t/2)) p (1-p) := by
  refine ⟨g.gen,amount_stat _,g.w₁,g.w₂,g.portion,
    ⟨sub_nonneg.mpr g.portion.2,sub_le_self _ g.portion.1⟩,g.geometric,?_,?_⟩
  · exact balance_eventually.mono fun m hm j hj z hz => (hm j hj z hz).2
  · exact fun h => (g.back h).congr fun i => by rw [amount_five]

theorem Regime.balance_profile (g : Regime n k t p) :
    ProfileAt n imbalance (wt t) (wt (t/2)) (p*response (wt t)) ((1-p)*response (wt (t/2))) := by
  have hh {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (1/2:ℝ) (9/10)) :
      u*response v ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hu.1 (response_mem hv).1,
      (mul_le_of_le_one_right hu.1 (response_mem hv).2).trans hu.2⟩
  exact ⟨g.gen,imbalance_stat,g.w₁,g.w₂,hh g.portion g.w₁,
    hh ⟨sub_nonneg.mpr g.portion.2,sub_le_self _ g.portion.1⟩ g.w₂,g.geometric,
    balance_eventually.mono (fun m hm j hj z hz => (hm j hj z hz).1),g.gap_limit⟩

theorem initials (N : ℕ) :
    deficit N = imbalance (initial N) + Fstar N ∧
    excess N = imbalance (initial N) - (counts 2 N+counts 4 N) := by
  have hs := (digit_stats (prefix_valid (List.take_prefix N (W N)) (all_valid N))).1
  have he : (N:ℝ) = counts 1 N + counts 2 N + counts 3 N + counts 4 N + Fstar N := by
    change (initial N).length = _ at hs
    rw [initial_length] at hs
    unfold Fstar counts hist initial
    exact_mod_cast hs
  simp only [deficit,imbalance,amount_prefix,excess,Fstar,sizeR,initial_length]
  unfold Fstar at he
  constructor <;> linarith

theorem evens_small (hn : Tendsto n atTop atTop) (hc : ∀ᶠ i in atTop, N i ≤ L (n i)) :
    Tendsto (fun i => (counts 2 (N i)+counts 4 (N i))/F (n i)) atTop (𝓝 0) := by
  have hh := ((poly_div_F 4).comp hn).const_mul (200*6^4)
  rw [mul_zero] at hh
  refine approach_zero ?_ hh
  filter_upwards [hn.eventually F_positive,hn.eventually (eventually_ge_atTop 12),hc] with i hp hi hv
  have hh : initial (N i) <+: layer (n i) 0 := by rw [initial_at hv]; exact List.take_prefix _ _
  have h₂ := even_prefix_bound hi (j:=0) (Nat.zero_le _) (z:=2) (by decide) hh
  have h₄ := even_prefix_bound hi (j:=0) (Nat.zero_le _) (z:=4) (by decide) hh
  rw [amount_prefix] at h₂ h₄
  simp only [Function.comp_apply]
  rw [abs_of_nonneg (div_nonneg (add_nonneg (counts_nn _ _) (counts_nn _ _)) hp.le),←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  refine le_trans (by linarith : _ ≤ 200*budget (n i)) ?_
  rw [mul_assoc,←mul_pow,budget]
  gcongr; linarith [Nat.cast_nonneg (α:=ℝ) (n i)]

theorem Regime.positions (g : Regime n k t p) (hc : ∀ᶠ i in atTop, N i ≤ L (n i))
    (hx : Tendsto (fun i => part (N i) (n i)) atTop (𝓝 x)) :
    Tendsto (fun i => Fstar (N i)/F (n i)) atTop (𝓝 (fiveLaw t p x)) ∧
    Tendsto (fun i => deficit (N i)/F (n i)) atTop (𝓝 (threeLaw t p x)) ∧
    Tendsto (fun i => excess (N i)/F (n i)) atTop (𝓝 (oneLaw t p x)) := by
  have h₁ := g.count_profile.prefix hc hx
  have h₂ := g.balance_profile.prefix hc hx
  have h₃ := h₂.sub (evens_small g.gen hc)
  rw [sub_zero] at h₃
  refine ⟨h₁,(h₁.add h₂).congr (fun i => ?_),h₃.congr (fun i => ?_)⟩
  · rw [(initials _).1,add_div,add_comm]
    rfl
  · rw [(initials _).2,sub_div]

end RunAppend
