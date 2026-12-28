module

public import Paper.Stirling

@[expose] public section

/-! The exponential rate per generation supplied by one dyadic scale.
Here t is generation divided by the scale. -/
open Real Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def Ecurve (t : ℝ) := entropy (t-1)/t
def G (t : ℝ) := (entropy (max (t-1) 2) + (min (t-1) 2 - 2)*log 2)/t
def envelope (t : ℝ) := max (G t) (G (t/2))

theorem G_low {t : ℝ} (h : t ≤ 3) : G t = (t-1)*log 2/t := by
  have h₁ : t-1 ≤ 2 := by linarith
  rw [G,max_eq_right h₁,min_eq_left h₁,entropy,show (2:ℝ)-1=1 by norm_num,log_one]
  ring

theorem G_high {t : ℝ} (h : 3 ≤ t) : G t = Ecurve t := by
  have h₁ : 2 ≤ t-1 := by linarith
  rw [G,max_eq_left h₁,min_eq_right h₁,sub_self,zero_mul,add_zero]; rfl

theorem G_cont {t : ℝ} (ht : 0 < t) : ContinuousAt G t := by
  have h : 2 ≤ max (t-1) 2 := le_max_right _ _
  have h₁ : max (t-1) 2 ≠ 0 := by linarith
  have h₂ : max (t-1) 2 - 1 ≠ 0 := by linarith
  unfold G entropy
  fun_prop (disch:= first | assumption | linarith)

theorem envelope_cont {t : ℝ} (ht : 0 < t) : ContinuousAt envelope t := by
  exact (G_cont ht).max ((G_cont (by positivity : 0 < t/2)).comp (f:=fun x => x/2)
    (continuousAt_id.div_const (2:ℝ)))

theorem entropy_deriv {x : ℝ} (h : 1 < x) :
    HasDerivAt entropy (log x - log (x-1)) x := by
  have h₀ : x ≠ 0 := by linarith
  have h₁ : x-1 ≠ 0 := by linarith
  have d := hasDerivAt_id' x
  have e := d.sub_const 1
  have hd := (d.mul (d.log h₀)).sub (e.mul (e.log h₁))
  convert hd using 1 <;> try rfl
  field_simp
  ring

theorem Ecurve_deriv {t : ℝ} (h : 2 < t) :
    HasDerivAt Ecurve ((log (t-1)-log ((t-2)^2))/t^2) t := by
  have he := entropy_deriv (by linarith : 1 < t-1)
  have d := hasDerivAt_id' t
  have hd := (he.comp t (d.sub_const 1)).div d (by linarith)
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply,entropy,show t-1-1=t-2 by ring,Real.log_pow]
  push_cast; ring

theorem c_square : c^2 - 5*c + 5 = 0 := by
  rw [c,tau_eq]; nlinarith [goldenRatio_sq]

theorem G_center : G c = log φ := by
  rw [G_high (by linarith [c_bounds.1] : 3 ≤ c), Ecurve,c,add_sub_cancel_left]
  have ht : 0 < 1+τ := by linarith [tau_bounds.1]
  rw [div_eq_iff ht.ne']
  have := rate_center
  unfold rate at this
  linarith

theorem Ecurve_up : StrictMonoOn Ecurve (Icc 3 c) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (Ecurve_deriv (by linarith [hx.1] : 2 < x)).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Icc] at ht
  rw [(Ecurve_deriv (by linarith [ht.1] : 2 < t)).deriv]
  have hp : 0 < t-2 := by linarith [ht.1]
  have he : (t-2)^2 < t-1 := by
    nlinarith [c_square, mul_pos (sub_pos.mpr ht.2)
      (show 0 < c+t-5 by linarith [c_bounds.1,ht.1])]
  exact div_pos (sub_pos.mpr (log_lt_log (by positivity) he)) (by nlinarith [ht.1])

theorem Ecurve_down : StrictAntiOn Ecurve (Ici c) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x hx => (Ecurve_deriv (by linarith [mem_Ici.mp hx,c_bounds.1] :
      2 < x)).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  have he : t-1 < (t-2)^2 := by
    nlinarith [c_square, mul_pos (sub_pos.mpr ht)
      (show 0 < c+t-5 by linarith [c_bounds.1])]
  rw [(Ecurve_deriv (by linarith [c_bounds.1] : 2 < t)).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (log_lt_log (by linarith [c_bounds.1]) he))
    (by nlinarith [c_bounds.1])

theorem G_low_lt {x y : ℝ} (hx : 0 < x) (h : x < y) (hy : y ≤ 3) :
    G x < G y := by
  rw [G_low (le_trans h.le hy),G_low hy,div_lt_div_iff₀ hx (hx.trans h)]
  linarith [mul_lt_mul_of_pos_right h (log_pos (by norm_num : (1:ℝ) < 2))]

theorem G_up : StrictMonoOn G (Icc 1 c) := by
  intro x hx y hy h
  have hp : 0 < x := by linarith [hx.1]
  by_cases h₀ : y ≤ 3
  · exact G_low_lt hp h h₀
  have h₁ : 3 < y := by linarith
  rcases lt_or_ge x 3 with h₂|h₂
  · refine (G_low_lt hp h₂ le_rfl).trans ?_
    rw [G_high le_rfl,G_high h₁.le]
    exact Ecurve_up ⟨le_rfl,by linarith [c_bounds.1]⟩ ⟨h₁.le,hy.2⟩ h₁
  · rw [G_high h₂,G_high h₁.le]
    exact Ecurve_up ⟨h₂,hx.2⟩ ⟨h₁.le,hy.2⟩ h

theorem G_down : StrictAntiOn G (Ici c) := by
  intro x hx y hy h
  rw [G_high (by linarith [mem_Ici.mp hx,c_bounds.1] : 3 ≤ x),
    G_high (by linarith [mem_Ici.mp hy,c_bounds.1] : 3 ≤ y)]
  exact Ecurve_down hx hy h

theorem G_max {t : ℝ} (ht : 1 ≤ t) : G t ≤ log φ := by
  rw [←G_center]
  rcases le_total t c with h|h
  · exact G_up.monotoneOn ⟨ht,h⟩ ⟨ht.trans h,le_rfl⟩ h
  · exact G_down.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

theorem log_four : log 4 = 2 * log 2 := by
  have h := log_pow 2 2
  norm_num at h
  exact h

theorem G_six : G 2 < G 6 ∧ G 6 < G 3 := by
  have h : log ((2:ℝ)^11) < log (5^5) := log_lt_log (by norm_num) (by norm_num)
  have h' : log ((5:ℝ)^5) < log (2^12) := log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h h'
  push_cast at h h'
  rw [G_low (by norm_num : (2:ℝ) ≤ 3),G_low le_rfl,G_high (by norm_num : (3:ℝ) ≤ 6),
      Ecurve,entropy]
  norm_num
  constructor <;> linarith [log_four]

theorem G_five : G (5/2) < G 5 := by
  have h : log ((3:ℝ)^3) < log (2^5) := log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  rw [G_low (by norm_num : (5:ℝ)/2 ≤ 3),G_high (by norm_num : (3:ℝ) ≤ 5),Ecurve,entropy]
  norm_num
  linarith [log_four]

theorem crossing_exists : ∃ t ∈ Ioo (5:ℝ) 6, G t = G (t/2) := by
  have hc : ContinuousOn (fun t => G t-G (t/2)) (Icc (5:ℝ) 6) := by
    intro t ht
    have hp : 0 < t := by linarith [ht.1]
    exact ((G_cont hp).sub ((G_cont (by positivity : 0 < t/2)).comp (f:=fun x => x/2)
      (continuousAt_id.div_const _))).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (by norm_num : (5:ℝ) ≤ 6) hc
    (show (0:ℝ) ∈ Ioo (G 6-G (6/2)) (G 5-G (5/2)) from
      ⟨by rw [show (6:ℝ)/2=3 by norm_num]; exact sub_neg.mpr G_six.2,
       sub_pos.mpr G_five⟩)
  exact ⟨t,ht,sub_eq_zero.mp he⟩

noncomputable def crossing := Classical.choose crossing_exists
def floorG := G crossing

theorem crossing_bounds : 5 < crossing ∧ crossing < 6 :=
  (Classical.choose_spec crossing_exists).1
theorem crossing_eq : G crossing = G (crossing/2) :=
  (Classical.choose_spec crossing_exists).2

theorem crossing_formula : (crossing-1)*log (crossing-1)-(crossing-2)*log (crossing-2) =
    (crossing-2)*log 2 := by
  have hp : 0 < crossing := by linarith [crossing_bounds.1]
  have h := crossing_eq
  rw [G_high (by linarith [crossing_bounds.1] : 3 ≤ crossing),
    G_low (by linarith [crossing_bounds.2] : crossing/2 ≤ 3),Ecurve,entropy,
    show crossing-1-1=crossing-2 by ring] at h
  field_simp at h
  linarith

theorem crossing_window : c < crossing ∧ crossing < 2*c := by
  constructor <;> linarith [crossing_bounds.1,crossing_bounds.2,c_bounds.1,c_bounds.2]

theorem crossing_left {t : ℝ} (hl : c ≤ t) (hu : t < crossing) :
    G (t/2) < G t := by
  have h₁ := G_up (a:=t/2) (b:=crossing/2)
    ⟨by linarith [c_bounds.1],by linarith [crossing_window.2]⟩
    ⟨by linarith [crossing_bounds.1],by linarith [crossing_window.2]⟩ (by linarith)
  rw [←crossing_eq] at h₁
  exact h₁.trans (G_down (mem_Ici.mpr hl) (mem_Ici.mpr crossing_window.1.le) hu)

theorem crossing_right {t : ℝ} (hl : crossing < t) (hu : t ≤ 2*c) :
    G t < G (t/2) := by
  have h₁ := G_down (mem_Ici.mpr crossing_window.1.le)
    (mem_Ici.mpr (by linarith [crossing_window.1] : c ≤ t)) hl
  rw [crossing_eq] at h₁
  exact h₁.trans (G_up ⟨by linarith [crossing_bounds.1],by linarith [crossing_window.2]⟩
    ⟨by linarith [crossing_bounds.1],by linarith⟩ (by linarith))

theorem crossing_unique {t : ℝ} (ht : t ∈ Icc c (2*c)) (he : G t = G (t/2)) :
    t = crossing := by
  rcases lt_trichotomy t crossing with h|h|h
  · exact False.elim ((crossing_left ht.1 h).ne he.symm)
  · exact h
  · exact False.elim ((crossing_right h ht.2).ne he)

theorem floorG_low : G 6 < floorG := G_down (mem_Ici.mpr crossing_window.1.le)
    (mem_Ici.mpr (by linarith [c_bounds.2] : c ≤ 6)) crossing_bounds.2

theorem floorG_high : floorG < log φ := by
  rw [←G_center]
  exact G_down (mem_Ici.mpr le_rfl) (mem_Ici.mpr crossing_window.1.le) crossing_window.1

theorem envelope_bounds {t : ℝ} (ht : t ∈ Icc c (2*c)) :
    envelope t ∈ Icc floorG (log φ) := by
  have h₁ := ht.1
  have h₂ := ht.2
  constructor
  · rcases le_total t crossing with h|h
    · exact le_max_of_le_left (G_down.antitoneOn (mem_Ici.mpr h₁)
        (mem_Ici.mpr crossing_window.1.le) h)
    · rw [floorG,crossing_eq]
      exact le_max_of_le_right (G_up.monotoneOn
        ⟨by linarith [crossing_bounds.1],by linarith [crossing_window.2]⟩
        ⟨by linarith [crossing_bounds.1],by linarith⟩ (by linarith))
  · exact max_le (G_max (by linarith [c_bounds.1])) (G_max (by linarith [c_bounds.1]))

theorem envelope_c : envelope c = log φ := by
  rw [envelope,G_center,max_eq_left (G_max (by linarith [c_bounds.1] : 1 ≤ c/2))]

theorem envelope_crossing : envelope crossing = floorG := by
  rw [envelope,←crossing_eq,max_self]; rfl

end RunAppend
