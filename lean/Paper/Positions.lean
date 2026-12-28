module

public import Paper.Balance
public import Paper.Split

@[expose] public section

noncomputable section Blocks

/-! Descendant rows in the binary expansion of one generation. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Blocks

noncomputable section Descent

/-! A subsequential prefix descends into one of two child intervals.
The normalized signed error stays constant along this descent. -/
open Real Filter Topology Set
namespace RunAppend

structure Inside (n : ℕ → ℕ) (S : Word → ℝ) (h j : ℕ) (x y : ℝ) : Prop where
  index : j ≤ h
  witness : ∃ z : ℕ → Word, (∀ᶠ i in atTop, z i <+: block (n i) h j) ∧
    Tendsto (fun i => sizeR (z i)/lengthR (n i)) atTop (𝓝 x) ∧
    Tendsto (fun i => S (z i)/F (n i)) atTop (𝓝 y)

structure ProfileAt (n : ℕ → ℕ) (S : Word → ℝ) (u v a b : ℝ) : Prop where
  gen : Tendsto n atTop atTop
  stat : Statistic S
  u_mem : u ∈ Icc (1/2:ℝ) (9/10)
  v_mem : v ∈ Icc (1/2:ℝ) (9/10)
  a_mem : a ∈ Icc (0:ℝ) 1
  b_mem : b ∈ Icc (0:ℝ) 1
  rate : ∀ h : ℕ, ∃ f ≤ (9/10:ℝ)^h, Tendsto (fun i => F (n i-h)/F (n i)) atTop (𝓝 f)
  bound : ∀ᶠ m in atTop, ∀ j ≤ height m, ∀ z : Word, z <+: layer m j → |S z| ≤ 6000*F m
  root : ∀ h : ℕ, Tendsto (fun i => S (W (n i-h))/F (n i)) atTop (𝓝 (a*u^h+b*v^h))

theorem often_word {P : ℕ → Word → Prop} (h : ∃ᶠ i in atTop, ∃ z, P i z) :
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧ ∃ z : ℕ → Word, ∀ i, P (w i) (z i) := by
  have hh (i : ℕ) : ∃ j z, i ≤ j ∧ P j z := by
    obtain ⟨j,hj,z,hz⟩ := frequently_atTop.mp h i
    exact ⟨j,z,hj,hz⟩
  choose w z hw hz using hh
  exact ⟨w,tendsto_atTop_mono hw tendsto_id,z,hz⟩

variable {n : ℕ → ℕ} {S : Word → ℝ} {u v a b x y : ℝ} {h j : ℕ}

theorem ProfileAt.comp (g : ProfileAt n S u v a b) {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) :
    ProfileAt (n ∘ w) S u v a b := by
  refine ⟨g.gen.comp hw,g.stat,g.u_mem,g.v_mem,g.a_mem,g.b_mem,?_,g.bound,
    fun h => (g.root h).comp hw⟩
  intro h
  obtain ⟨f,hf,he⟩ := g.rate h
  exact ⟨f,hf,he.comp hw⟩

theorem Inside.range (p : Inside n S h j x y) (hn : Tendsto n atTop atTop) :
    x ∈ Icc (0:ℝ) (span h j) := by
  obtain ⟨z,hz,hx,_⟩ := p.witness
  constructor
  · exact ge_of_tendsto hx (Eventually.of_forall fun i =>
      div_nonneg (size_nn _) (Nat.cast_nonneg _))
  · exact le_of_tendsto_of_tendsto hx (block_size hn p.index)
      (hz.mono fun i hi => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr hi.length_le) (Nat.cast_nonneg _))

theorem Inside.mass (p : Inside n S h j x y) (g : ProfileAt n S u v a b) :
    |y| ≤ 6000*(9/10)^h := by
  obtain ⟨z,hz,_,hy⟩ := p.witness
  obtain ⟨f,hf,he⟩ := g.rate h
  have hm := top_rewind g.gen h
  refine le_trans (le_of_tendsto_of_tendsto hy.abs (he.const_mul 6000) ?_) (by gcongr)
  filter_upwards [hz,g.gen.eventually F_positive,hm.eventually g.bound,
    (height_top.comp hm).eventually (eventually_ge_atTop j)] with i hi hp hb hd
  rw [abs_div,abs_of_pos hp,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb j hd _ hi) hp.le

theorem ProfileAt.model (g : ProfileAt n S u v a b) (hj : j ≤ h) (x : ℝ) :
    |partialAt u v a b h j x| ≤ 2*(9/10)^h := by
  have hh {w c : ℝ} (hw : w ∈ Icc (1/2:ℝ) (9/10)) (hc : c ∈ Icc (0:ℝ) 1) :
      |c*branch w h j*law w (x/span h j)| ≤ (9/10)^h := by
    have hw' := prob_of_mem hw
    have hl := law_mem hw' (x/span h j)
    have ht := branch_pos hw' h j
    have hnn := mul_nonneg hc.1 ht.le
    rw [abs_of_nonneg (mul_nonneg hnn hl.1)]
    exact (mul_le_of_le_one_right hnn hl.2).trans
      ((mul_le_of_le_one_left ht.le hc.2).trans (branch_bound hw hj))
  unfold partialAt
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh g.u_mem g.a_mem) (hh g.v_mem g.b_mem))

theorem Inside.descend (p : Inside n S h j x y) (g : ProfileAt n S u v a b) :
    ∃ (m : ℕ → ℕ) (i : ℕ) (z r : ℝ),
      ProfileAt m S u v a b ∧ Inside m S (h+1) i z r ∧
      y - partialAt u v a b h j x = r - partialAt u v a b (h+1) i z := by
  obtain ⟨s,hs,hx,hy⟩ := p.witness
  have hd : ∀ᶠ l in atTop,
      (∃ z : Word, z <+: block (n l) (h+1) j ∧ Patch (s l) z) ∨
      (∃ z : Word, z <+: block (n l) (h+1) (j+1) ∧
        Patch (s l) (block (n l) (h+1) j ++ z)) := by
    filter_upwards [hs,g.gen.eventually (block_split h j)] with l hl he
    obtain ⟨v,hv,hp⟩ := he.prefix hl
    rcases prefix_split hv with ha|⟨z,hz,rfl⟩
    · exact .inl ⟨v,ha,hp⟩
    · exact .inr ⟨z,hz,hp⟩
  have hj := p.index
  have hj' : j ≤ h+1 := by omega
  have hu := prob_of_mem g.u_mem
  have hv := prob_of_mem g.v_mem
  rcases frequently_or_distrib.mp hd.frequently with hl|hr
  · obtain ⟨w,hw,z,hz⟩ := often_word hl
    have hn := g.gen.comp hw
    have hp : Inside (n ∘ w) S (h+1) j x y :=
      ⟨hj',z,Eventually.of_forall (fun i => (hz i).1),
        patch_limit hn lengthR_top size_stat (Eventually.of_forall (fun i => (hz i).2)) (hx.comp hw),
        patch_limit hn F_top g.stat (Eventually.of_forall (fun i => (hz i).2)) (hy.comp hw)⟩
    exact ⟨_,_,_,_,g.comp hw,hp,by rw [partialAt_L hu hv a b hj (hp.range hn).2]⟩
  · obtain ⟨w,hw,z,hz⟩ := often_word hr
    have hn := g.gen.comp hw
    have hp := patch_limit hn lengthR_top size_stat (Eventually.of_forall (fun i => (hz i).2))
      (hx.comp hw)
    have hq := patch_limit hn F_top g.stat (Eventually.of_forall (fun i => (hz i).2)) (hy.comp hw)
    have h₁ := hp.sub (block_size hn hj')
    have h₂ := hq.sub (block_limit hn F_top g.stat (g.comp hw).root hj')
    have hc : Inside (n ∘ w) S (h+1) (j+1) (x-span (h+1) j) (y-totalAt u v a b (h+1) j) := by
      refine ⟨by omega,z,Eventually.of_forall (fun i => (hz i).1),h₁.congr ?_,h₂.congr ?_⟩
      · intro i; simp only [Function.comp_apply,size_append,add_div,add_sub_cancel_left]
      · intro i; simp only [Function.comp_apply,g.stat.append,add_div,add_sub_cancel_left]
    refine ⟨_,_,_,_,g.comp hw,hc,?_⟩
    rw [partialAt_R hu hv a b hj (sub_nonneg.mp (hc.range hn).1)]
    ring

theorem Inside.exact (p : Inside n S h j x y) (g : ProfileAt n S u v a b) :
    y = partialAt u v a b h j x := by
  have he (d : ℕ) {n : ℕ → ℕ} {h j : ℕ} {x y : ℝ}
      (p : Inside n S h j x y) (g : ProfileAt n S u v a b) :
      |y-partialAt u v a b h j x| ≤ 6002*(9/10)^(h+d) := by
    induction d generalizing n h j x y with
    | zero =>
      rw [Nat.add_zero]
      exact (abs_sub _ _).trans (by linarith [p.mass g,g.model p.index x])
    | succ d ih =>
      obtain ⟨m,i,z,r,hm,hp,hx⟩ := p.descend g
      rw [hx,show h+d.succ=h+1+d by omega]
      exact ih hp hm
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num)).const_mul (6002*(9/10)^h)
  rw [mul_zero] at hh
  have hz : |y-partialAt u v a b h j x| ≤ 0 := by
    refine ge_of_tendsto hh (Eventually.of_forall fun d => ?_)
    rw [mul_assoc,←pow_add]
    exact he d p g
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

end RunAppend

end Descent

noncomputable section Positions

/-! The limiting three position profiles for arbitrary cuts. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Positions
