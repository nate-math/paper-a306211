module

public import Paper.Blocks

@[expose] public section

/-! A subsequential prefix descends into one of two child intervals.
The normalized signed error stays constant along this descent. -/
open Real Filter Topology Set
noncomputable section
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
