module

public import Paper.Width

@[expose] public section

noncomputable section ErrorCurve

/-! The crossover curve. Its value is the mass omitted by cutting off
the two exits at logarithmic width z. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem Φ_strict : StrictMono Φ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(Φ_deriv x).deriv]
  exact density_pos _

theorem passMass_pos (y z : ℝ) : 0 < passMass y z := by
  have h₁ : 0 ≤ 1-Φ (y+τ*z/σ) := sub_nonneg.mpr (Φ_bounds _).2
  have h₂ : 0 < Φ (y-z/σ) := (Φ_bounds (y-z/σ-1)).1.trans_lt
    (Φ_strict (by linarith))
  have hp := goldenRatio_pos
  have ht : 0 < τ := by linarith [tau_bounds.1]
  unfold passMass; positivity

theorem retained_pos (y z : ℝ) : 0 < retainedMass y z :=
  div_pos (passMass_pos _ _) (zero_lt_one.trans_le (shape_bounds _).1)

theorem shape_retained (y z : ℝ) : retainedMass y z * shape y = passMass y z :=
  div_mul_cancel₀ _ (zero_lt_one.trans_le (shape_bounds _).1).ne'

theorem retained_anti (y : ℝ) : StrictAnti (retainedMass y) := by
  intro z w h
  have ht : 0 < τ := by linarith [tau_bounds.1]
  have hs := sigma_pos
  have hh : Φ (y+τ*z/σ) < Φ (y+τ*w/σ) := Φ_strict (by gcongr)
  have he : Φ (y-w/σ) < Φ (y-z/σ) := Φ_strict (by gcongr)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (add_lt_add
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hh 1) ht)
    (mul_lt_mul_of_pos_left he goldenRatio_pos)) (by positivity))
    (zero_lt_one.trans_le (shape_bounds _).1)

theorem retained_mem (y : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    retainedMass y z ∈ Icc (0:ℝ) 1 :=
  ⟨(retained_pos _ _).le,((retained_anti y).antitone hz).trans_eq (retained_zero y)⟩

theorem mismatch_strict (y : ℝ) : StrictMono (mismatch y) :=
  fun _ _ hz => sub_lt_sub_left (retained_anti y hz) 1

theorem mismatch_mem (y : ℝ) {z : ℝ} (hz : 0 < z) :
    mismatch y z ∈ Ioo (0:ℝ) 1 :=
  ⟨(mismatch_zero y).symm.trans_lt (mismatch_strict y hz),
   sub_lt_self _ (retained_pos _ _)⟩

theorem mismatch_cont : Continuous (fun p : ℝ × ℝ => mismatch p.1 p.2) := by
  apply continuous_const.sub
  apply Continuous.div _ (shape_cont.comp continuous_fst)
  · intro p; exact (zero_lt_one.trans_le (shape_bounds _).1).ne'
  · unfold passMass
    exact continuous_const.mul ((continuous_const.mul
      (continuous_const.sub (Φ_cont.comp (continuous_fst.add
        ((continuous_const.mul continuous_snd).div_const _))))).add
      (continuous_const.mul (Φ_cont.comp (continuous_fst.sub (continuous_snd.div_const _)))))

theorem mismatch_top (y : ℝ) : Tendsto (mismatch y) atTop (𝓝 1) := by
  have ht : 0 < τ := by linarith [tau_bounds.1]
  have hs := sigma_pos
  have ha : Tendsto (fun z : ℝ => y+τ*z/σ) atTop atTop :=
    tendsto_atTop_add_const_left _ y ((tendsto_id.const_mul_atTop ht).atTop_div_const hs)
  have hb : Tendsto (fun z : ℝ => y-z/σ) atTop atBot := by
    simpa only [sub_eq_add_neg,Function.comp_def,id_eq] using
      tendsto_atBot_add_const_left atTop y (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hs))
  have hh := (((((Φ_top.comp ha).const_sub 1).const_mul τ).add
    ((Φ_bot.comp hb).const_mul φ)).const_mul (2/√5)).div_const (shape y)
  simp only [sub_self,mul_zero,zero_add,zero_div] at hh
  have he := hh.const_sub 1
  rw [sub_zero] at he
  exact he

theorem mismatch_lipschitz (y z w : ℝ) :
    |mismatch y z - mismatch y w| ≤ 6*|z-w| := by
  have hs := sigma_pos
  have ht : 0 < τ := by linarith [tau_bounds.1]
  have he := (shape_bounds y).1
  have hh := abs_nonneg (z-w)
  have ha : |Φ (y+τ*w/σ)-Φ (y+τ*z/σ)| ≤ (3/2)*|z-w| := by
    refine (Φ_lipschitz _ _).trans ?_
    rw [abs_sub_comm,add_sub_add_left_eq_sub,←sub_div,←mul_sub,abs_div,abs_mul,
      abs_of_pos ht,abs_of_pos hs,div_le_iff₀ hs]
    nlinarith [tau_bounds.2,sigma_bounds.1]
  have hb : |Φ (y-z/σ)-Φ (y-w/σ)| ≤ |z-w| := by
    refine (Φ_lipschitz _ _).trans ?_
    rw [sub_sub_sub_cancel_left,←sub_div,abs_div,abs_sub_comm w,abs_of_pos hs,div_le_iff₀ hs]
    nlinarith [sigma_bounds.1]
  rw [mismatch,mismatch,sub_sub_sub_cancel_left,abs_sub_comm,retainedMass,retainedMass,
    ←sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le he)]
  refine (div_le_self (abs_nonneg _) he).trans ?_
  unfold passMass
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/√5)]
  refine (mul_le_of_le_one_left (abs_nonneg _) factor_bounds.2).trans ?_
  rw [add_sub_add_comm,←mul_sub,←mul_sub,sub_sub_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos goldenRatio_pos]
  have h₁ := mul_le_mul_of_nonneg_left ha ht.le
  have h₂ := mul_le_mul_of_nonneg_left hb goldenRatio_pos.le
  nlinarith [tau_bounds.2,phi_bounds.2]

end RunAppend

end ErrorCurve

noncomputable section WindowFit

/-! A simultaneous upper bound for every event and lower bound for
the event of seeing a five. The two bounds survive splicing. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem mismatch_range (y : ℝ) {z : ℝ} (hz : 0 ≤ z) : mismatch y z ∈ Icc (0:ℝ) 1 := by
  have h := retained_mem y hz
  unfold mismatch
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

structure WindowFit (s : ℕ) (r : ℝ) (x : Word) (e : ℝ) : Prop where
  upper : ∀ A, |deviate s A x| ≤ r*sizeR x+e
  lower : deviate s avoid x ≤ -r*sizeR x+e

variable {s N : ℕ} {r e d : ℝ} {x y v : Word}

theorem WindowFit.weaken (g : WindowFit s r x e) (h : e ≤ d) : WindowFit s r x d :=
  ⟨fun A => (g.upper A).trans (by gcongr),g.lower.trans (by gcongr)⟩

theorem avoid_nonpos (s : ℕ) (x : Word) : deviate s avoid x ≤ 0 := by
  rw [deviate,five_absent,mul_one,sub_nonpos]
  exact (read_mem _ _ _ _).2

theorem WindowFit.trivial (s : ℕ) (hr : r ∈ Icc (0:ℝ) 1) (x : Word) :
    WindowFit s r x (sizeR x) := by
  have hn := size_nn x
  exact ⟨fun A => (deviate_le _ _ _).trans (le_add_of_nonneg_left (mul_nonneg hr.1 hn)),
    (avoid_nonpos _ _).trans (by linarith [mul_le_of_le_one_left hn hr.2])⟩

theorem WindowFit.join (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) (hp : Patch v (x++y))
    (hx : WindowFit s r x e) (hy : WindowFit s r y d) :
    WindowFit s r v (e+d+50*s) := by
  have hl : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hh := size_stat.patch hp
  rw [size_append,abs_le] at hh
  have ha := mul_le_mul_of_nonneg_left hh.1 hr.1
  have hb := mul_le_mul_of_nonneg_left hh.2 hr.1
  constructor
  · intro A
    have ht := (deviate_cost hs A).join hp.edits
    push_cast at ht
    linarith [hx.upper A,hy.upper A,hr.2]
  · have ht := (deviate_cost hs avoid).edits hp.edits
    push_cast at ht
    linarith [abs_le.mp ht,abs_le.mp ((deviate_cost hs avoid).almost x y),
      hx.lower,hy.lower,hr.2]

theorem WindowFit.patch (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) (hp : Patch v x)
    (hx : WindowFit s r x e) : WindowFit s r v (e+50*s) := by
  have hh := WindowFit.join hs hr (x:=x) (y:=[]) (v:=v) (by simpa) hx
    (WindowFit.trivial s hr [])
  simpa [sizeR] using hh

theorem empirical_gap (hs : 0 < s) (A : Set Word) (x : Word) :
    |sizeR x*(empirical s A x - fibLaw s A) - deviate s A x| ≤ s := by
  have hl : (samples s x:ℝ) ≤ sizeR x := Nat.cast_le.mpr (by unfold samples; omega)
  have hu : sizeR x ≤ (samples s x:ℝ)+s := by
    unfold sizeR; exact_mod_cast (by unfold samples; omega : x.length ≤ samples s x+s)
  have hc : (samples s x:ℝ)*empirical s A x = ordinary s A x := by
    by_cases hz : samples s x = 0
    · simp [ordinary,startsIn,hz]
    · rw [empirical,mul_div_cancel₀ _ (by positivity)]
  have he := reads_bounds hs A x (guardWord s)
  have hm := empirical_mem s A x
  have h₁ := mul_le_mul_of_nonneg_right hl hm.1
  have h₂ := mul_le_mul_of_nonneg_right hu hm.1
  rw [deviate,padded,abs_le]
  constructor <;> linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) s) hm.2]

theorem initial_size (N : ℕ) : sizeR (initial N) = N := by rw [sizeR,initial_length]

theorem WindowFit.compare (hs : 0 < s) (hn : 0 < N) (g : WindowFit s r (initial N) e) :
    r-(e+s)/N ≤ seeFive N s ∧ TV N s ≤ r+(e+s)/N := by
  have hp : (0:ℝ) < N := by positivity
  constructor
  · have he := empirical_gap hs avoid (initial N)
    have hu := g.lower
    rw [initial_size,five_absent] at he
    rw [initial_size] at hu
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',seeFive]
    linarith [abs_le.mp he]
  · apply ciSup_le
    intro A
    have he := empirical_gap hs A (initial N)
    have hu := g.upper A
    rw [initial_size] at he hu
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_div_cancel₀ _ hp.ne',←abs_of_pos hp,←abs_mul,abs_of_pos hp,abs_le]
    constructor <;> linarith [abs_le.mp he,abs_le.mp hu]

end RunAppend

end WindowFit

noncomputable section BlockMass

/-! Scaling the length of a fixed descendant by its natural weight. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem discount_span {n h j : ℕ} (hl : h+j ≤ n) (hj : j ≤ h) (k : ℕ) :
    discount k (n-h) j * span h j = discount k n 0 := by
  rw [discount,discount,Nat.sub_zero,span,branch,show 1-ρ=q by linarith [rho_q],q,
    ←pow_mul,←pow_add,mul_assoc,←pow_add,show n-h-j+(h-j+2*j)=n by omega]

theorem discount_length (n k : ℕ) : discount k n 0 * lengthR n = scaledL n k := by
  rw [discount,Nat.sub_zero,scaledL,mul_assoc]

variable {n k : ℕ → ℕ}

theorem Aligned.bounded (g : Aligned n k) :
    ∀ᶠ i in atTop, scaledL (n i) (k i) ∈ Icc (1/2:ℝ) 4 := by
  filter_upwards [g.active,g.top.eventually ample] with i hi hu
  constructor <;> linarith [abs_le.mp (length_profile hi),shape_bounds (peak (n i) (k i)),hu.1]

theorem Aligned.base_lower (g : Aligned n k) (h j : ℕ) :
    ∀ᶠ i in atTop, 1/2 ≤ discount (k i) (n i-h) j * lengthR (n i) := by
  filter_upwards [g.bounded,g.gen.eventually (eventually_gt_atTop 0)] with i hi hn
  refine hi.1.trans ?_
  rw [←discount_length]
  apply mul_le_mul_of_nonneg_right _ (L_pos hn).le
  rw [discount,discount,Nat.sub_zero]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega)) (pow_pos goldenRatio_pos _).le

theorem discount_block {n h j : ℕ} (hn : 0 < n) (hl : h+j ≤ n) (hj : j ≤ h) (k : ℕ) :
    discount k (n-h) j * sizeR (block n h j) =
      scaledL n k * (sizeR (block n h j)/lengthR n / span h j) := by
  rw [←discount_length,←discount_span hl hj k]
  have := span_pos h j
  have := L_pos hn
  field_simp

theorem Aligned.block_mass (g : Aligned n k) {h j : ℕ} (hj : j ≤ h) :
    Tendsto (fun i => discount (k i) (n i-h) j * sizeR (block (n i) h j) -
      shape (peak (n i) (k i))) atTop (𝓝 0) := by
  have hb := ((block_size g.gen hj).div_const (span h j)).sub_const 1
  rw [div_self (span_pos _ _).ne',sub_self] at hb
  have he := (hb.abs.const_mul 4).add ((rootM_top.comp g.top).const_div_atTop profileLConst)
  rw [abs_zero,mul_zero,zero_add] at he
  refine approach_zero ?_ he
  filter_upwards [g.active,g.bounded,g.gen.eventually (eventually_gt_atTop (h+j))] with i hi hu hn
  rw [discount_block (by omega) (by omega) hj]
  refine (abs_sub_le _ (scaledL (n i) (k i)) _).trans
    (add_le_add ?_ (length_profile hi))
  rw [←mul_sub_one,abs_mul,abs_of_nonneg (by linarith [hu.1] : 0 ≤ scaledL (n i) (k i))]
  exact mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)

structure WindowSeq (n k s : ℕ → ℕ) (z : ℝ) : Prop extends Centered n k where
  positive : ∀ᶠ i in atTop, 0 < s i
  norm : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z)

namespace WindowSeq
variable {s : ℕ → ℕ} {z : ℝ} (g : WindowSeq n k s z)
include g

theorem nn : 0 ≤ z := ge_of_tendsto g.norm (g.positive.mono fun _ hi => width_nn _ hi)

theorem high (h j : ℕ) :
    ∀ᶠ i in atTop, Strip (k i) (highD (k i) (s i)) (n i-h) j :=
  g.strip h j (.of_forall fun _ => by unfold highD; omega)
    (highD_limit g.top g.positive g.norm)

theorem high_toll (h j : ℕ) :
    Tendsto (fun i => toll (k i) (highD (k i) (s i)) (s i) (n i-h) j) atTop (𝓝 0) :=
  g.toll_limit h j (g.positive.mono fun _ hi => highD_cost _ hi)

theorem small_pad (h j : ℕ) :
    Tendsto (fun i => discount (k i) (n i-h) j * (s i:ℝ)) atTop (𝓝 0) := by
  refine approach_zero ?_ (g.high_toll h j)
  filter_upwards [g.high h j] with i hi
  have hp := discount_pos (k i) (n i-h) j
  rw [abs_of_nonneg (by positivity)]
  refine le_trans ?_ (hi.cost _)
  have he : (1:ℝ) ≤ 2000*((↑(n i-h:ℕ):ℝ)+1) := by
    linarith [Nat.cast_nonneg (α:=ℝ) (n i-h)]
  linarith [mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ discount (k i) (n i-h) j * (s i:ℝ))]

theorem spare {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, (s i:ℝ) ≤ ε * lengthR (n i) := by
  filter_upwards [(g.small_pad 0 0).eventually (ge_mem_nhds (half_pos hε)),
    g.base_lower 0 0] with i hi hl
  apply le_of_mul_le_mul_left _ (discount_pos (k i) (n i-0) 0)
  linarith [mul_le_mul_of_nonneg_left hl hε.le]

end WindowSeq
end RunAppend

end BlockMass

noncomputable section WholeFit

/-! A complete descendant block has the same transition profile as
its parent, for each fixed number of steps down the tree. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

variable {n k s : ℕ → ℕ} {z : ℝ}

theorem Aligned.target (g : Aligned n k) {h j : ℕ} (hj : j ≤ h) (hz : 0 ≤ z) :
    Tendsto (fun i => discount (k i) (n i-h) j *
      sizeR (block (n i) h j)*retainedMass (peak (n i) (k i)) z -
      passMass (peak (n i) (k i)) z) atTop (𝓝 0) := by
  have he := (g.block_mass hj).abs
  rw [abs_zero] at he
  refine approach_zero (Eventually.of_forall fun i => ?_) he
  have hm := retained_mem (peak (n i) (k i)) hz
  rw [←shape_retained,mul_comm (retainedMass _ _) _,←sub_mul,abs_mul,abs_of_nonneg hm.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hm.2

namespace WindowSeq
variable (g : WindowSeq n k s z) {h j : ℕ}
include g

theorem upper (hj : j ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ A : Set Word, |deviate (s i) A (block (n i) h j)| ≤
      mismatch (peak (n i) (k i)) z * sizeR (block (n i) h j) + ε*lengthR (n i) := by
  have he := ((g.target hj g.nn).sub (g.passage_limit h j
    (cut_shift g.top (highD_limit g.top g.positive g.norm) 2))).add (g.high_toll h j)
  rw [sub_zero,add_zero] at he
  filter_upwards [g.high h j,g.positive,g.base_lower h j,
    he.eventually (ge_mem_nhds (half_pos hε))] with i hi hs hl hu
  intro A
  have hh := event_passage hi hs A
  apply le_of_mul_le_mul_left _ (discount_pos (k i) (n i-h) j)
  unfold mismatch block at *
  linarith only [mul_le_mul_of_nonneg_left hl hε.le,hh,hu]

theorem lower (hj : j ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, deviate (s i) avoid (block (n i) h j) ≤
      -mismatch (peak (n i) (k i)) z * sizeR (block (n i) h j) + ε*lengthR (n i) := by
  rcases g.nn.eq_or_lt with hz|hz
  · subst z
    filter_upwards [g.gen.eventually (eventually_gt_atTop 0)] with i hi
    rw [mismatch_zero,neg_zero,zero_mul,zero_add]
    exact (avoid_nonpos _ _).trans (mul_nonneg hε.le (L_pos hi).le)
  obtain ⟨hd,ht⟩ := lowD_limit g.top g.positive g.norm hz
  have hh := g.strip h j (hd.mono fun _ hi => by omega) ht
  have htoll : Tendsto (fun i => toll (k i) (lowD (k i) (s i)) 1 (n i-h) j) atTop (𝓝 0) := by
    apply g.toll_limit
    filter_upwards [hd] with i hi
    rw [Nat.cast_one,one_mul]
    exact pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega)
  have he := (((g.passage_limit h j ht).sub (g.target hj hz.le)).add htoll).add (g.small_pad h j)
  rw [sub_zero,add_zero,add_zero] at he
  filter_upwards [g.positive,hh,cut_small g.top ht,hd,g.base_lower h j,
    he.eventually (ge_mem_nhds (half_pos hε))] with i hs hi hu hd hl he
  have ha := far_passage hi hu (lowD_radius hs (by omega))
  have hp := discount_pos (k i) (n i-h) j
  have hb := mul_le_mul_of_nonneg_left (padded_avoid (s:=s i) (d:=s i/3) (by omega)
    (block (n i) h j)) hp.le
  apply le_of_mul_le_mul_left _ hp
  rw [deviate,five_absent,mul_one,mismatch]
  unfold block at *
  linarith only [mul_le_mul_of_nonneg_left hl hε.le,ha,hb,he]

theorem whole (hj : j ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, WindowFit (s i) (mismatch (peak (n i) (k i)) z)
      (block (n i) h j) (ε*lengthR (n i)) := by
  filter_upwards [g.upper hj hε,g.lower hj hε] with i hu hl
  exact ⟨hu,hl⟩

end WindowSeq
end RunAppend

end WholeFit
