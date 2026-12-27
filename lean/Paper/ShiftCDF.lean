module

public import Paper.Zone

@[expose] public section

/-! Moving both arguments of a binomial CDF. The centering coordinate
may go to either infinity, provided the aspect tends to the central one. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem coord_change (k n b m : ℕ) (hm : 0 < m) :
    let u := √(m:ℝ)/rootM k
    let D := ((2:ℝ)^k-(m:ℝ))/rootM k
    let B := ((b:ℝ)-((n-birth k:ℕ):ℝ))/rootM k
    Y b m - peak n k =
      ((B+τ*D)/σ + (D/(1+u))*(peak n k/rootM k))/u := by
  let r := rootM k
  let w := √(m:ℝ)
  have hr : 0 < r := rootM_pos _
  have hw : 0 < w := by unfold w; positivity
  have hs := sigma_pos
  have hD : (((2:ℝ)^k-(m:ℝ))/r)/(1+w/r) = r-w := by
    rw [div_eq_iff (by positivity),←rootM_sq,←sq_sqrt (show (0:ℝ) ≤ m by positivity)]
    change (r^2-w^2)/r = (r-w)*(1+w/r)
    field_simp; ring
  dsimp only
  rw [hD,peak,Y,Y]
  push_cast
  change ((b:ℝ)-τ*m)/(σ*w)-(((n-birth k:ℕ):ℝ)-τ*2^k)/(σ*r) =
    ((((b:ℝ)-((n-birth k:ℕ):ℝ))/r + τ*((2^k-(m:ℝ))/r))/σ +
      (r-w)*((((n-birth k:ℕ):ℝ)-τ*2^k)/(σ*r)/r))/(w/r)
  field_simp; ring

variable {n k b m : ℕ → ℕ} {x y : ℝ}

theorem root_ratio_limit (hk : Tendsto k atTop atTop)
    (hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 y)) :
    Tendsto (fun i => √(m i:ℝ)/rootM (k i)) atTop (𝓝 1) := by
  have hh := ((hm.div_atTop (rootM_top.comp hk)).const_sub 1).sqrt
  rw [sub_zero,sqrt_one] at hh
  refine hh.congr fun i => ?_
  change √(1-((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)/rootM (k i)) = _
  rw [div_div,←sq,rootM_sq,one_sub_div (by positivity : (2:ℝ)^(k i) ≠ 0),sub_sub_cancel]
  rw [sqrt_div (by positivity)]; rfl

theorem Centered.Y_shift (g : Centered n k)
    (hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 x))
    (hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 y)) :
    Tendsto (fun i => Y (b i) (m i) - peak (n i) (k i)) atTop (𝓝 ((x+τ*y)/σ)) := by
  have hr := root_ratio_limit g.top hm
  have hp := g.displacement g.aspect
  rw [sub_self,zero_div] at hp
  have he := (((hb.add (hm.const_mul τ)).div_const σ).add
    ((hm.div (hr.const_add 1) (by norm_num)).mul hp)).div hr one_ne_zero
  rw [mul_zero,add_zero,div_one] at he
  refine he.congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with i hi
  have hl : 0 < m i := by
    by_contra! hu; simp [Nat.eq_zero_of_le_zero hu] at hi
  exact (coord_change _ _ _ _ hl).symm

theorem Centered.cdf_shift (g : Centered n k)
    (hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 x))
    (hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 y))
    (hu : ∀ᶠ i in atTop, b i ≤ 6*m i) :
    Tendsto (fun i => lower (b i) (m i) - (1-Φ (peak (n i) (k i)+(x+τ*y)/σ)))
      atTop (𝓝 0) := by
  have hr := root_ratio_limit g.top hm
  have ht : Tendsto (fun i => √(m i:ℝ)) atTop atTop :=
    (hr.pos_mul_atTop zero_lt_one (rootM_top.comp g.top)).congr fun i =>
      div_mul_cancel₀ _ (rootM_pos _).ne'
  have he := (ht.const_div_atTop cdfC).add ((g.Y_shift hb hm).sub_const ((x+τ*y)/σ)).abs
  rw [sub_self,abs_zero,zero_add] at he
  refine approach_zero ?_ he
  filter_upwards [hu,ht.eventually (eventually_gt_atTop 0)] with i hi hl
  have hp : 0 < m i := by
    by_contra! hx; simp [Nat.eq_zero_of_le_zero hx] at hl
  refine (abs_sub_le _ (1-Φ (Y (b i) (m i))) _).trans (add_le_add (cdf_approx hp hi) ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm,sub_sub]
  exact Φ_lipschitz _ _

end RunAppend
