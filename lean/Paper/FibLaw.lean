module

public import Paper.Tiles
public import Paper.Windows

@[expose] public section

/-! A finite expression for the Fibonacci event probabilities. -/
open Real Filter Topology
noncomputable section
namespace RunAppend

def padded (s : ℕ) (A : Set Word) (x : Word) := reads s A x (guardWord s)
def mixLength (s : ℕ) := sizeR (Gword (baseIndex s+1)) + ρ*sizeR (guardWord s)
def fibLaw (s : ℕ) (A : Set Word) :=
  (padded s A (Gword (baseIndex s+1)) + ρ*padded s A (guardWord s)) / mixLength s
def deviate (s : ℕ) (A : Set Word) (x : Word) := padded s A x-sizeR x*fibLaw s A
def fade (s h : ℕ) := ρ^(h-(baseIndex s+1))

theorem mixLength_pos (s : ℕ) : 0 < mixLength s := by
  have he : 0 < sizeR (Gword (baseIndex s+1)) :=
    Nat.cast_pos.mpr (by linarith [Gword_long (baseIndex s+1)])
  exact add_pos_of_pos_of_nonneg he (mul_nonneg rho_pos.le (size_nn _))

theorem fibLaw_mem (s : ℕ) (A : Set Word) : 0 ≤ fibLaw s A ∧ fibLaw s A ≤ 1 := by
  have h₁ := read_mem s A (Gword (baseIndex s+1)) (guardWord s)
  have h₂ := read_mem s A (guardWord s) (guardWord s)
  exact ⟨div_nonneg (add_nonneg h₁.1 (mul_nonneg rho_pos.le h₂.1)) (mixLength_pos _).le,
    (div_le_one (mixLength_pos _)).mpr
      (add_le_add h₁.2 (mul_le_mul_of_nonneg_left h₂.2 rho_pos.le))⟩

theorem deviate_le (s : ℕ) (A : Set Word) (x : Word) :
    |deviate s A x| ≤ sizeR x := by
  have hp := fibLaw_mem s A
  rw [deviate,padded,abs_le]
  constructor <;> linarith [read_mem s A x (guardWord s),mul_nonneg (size_nn x) hp.1,
    mul_le_of_le_one_right (size_nn x) hp.2]

theorem deviate_add {s : ℕ} (A : Set Word) (x y : Word)
    (hy : y = [] ∨ guardWord s <+: y) :
    deviate s A (x++y) = deviate s A x+deviate s A y := by
  simp only [deviate,padded,size_append,reads_exact A x y _ (guard_long s) hy]
  ring

theorem deviate_cost {s : ℕ} (hs : 0 < s) (A : Set Word) :
    Costed (deviate s A) s := by
  refine ⟨by positivity,fun x => ?_,fun x y => ?_⟩
  · exact (deviate_le s A x).trans (le_mul_of_one_le_left (size_nn _)
      (show (1:ℝ) ≤ s by exact_mod_cast hs))
  · simp only [deviate,padded,size_append]
    convert reads_almost hs A x y (guardWord s) using 2
    ring

theorem deviate_rec {s h : ℕ} (hh : baseIndex s ≤ h) (A : Set Word) :
    deviate s A (Gword (h+2)) = deviate s A (Gword (h+1))+deviate s A (Gword h) := by
  rw [Gword_step,deviate_add A _ _ (.inr (Gword_prefix hh))]

theorem deviate_falls {s h : ℕ} (hh : baseIndex s ≤ h) (A : Set Word) :
    deviate s A (Gword (h+1)) = -ρ*deviate s A (Gword h) := by
  induction hh with
  | refl =>
    have he := div_mul_cancel₀
      (padded s A (Gword (baseIndex s+1)) + ρ*padded s A (guardWord s)) (mixLength_pos s).ne'
    change fibLaw s A * mixLength s = _ at he
    unfold mixLength guardWord at he
    unfold deviate
    linarith
  | @step i hi ih =>
    change deviate s A (Gword (i+2)) = _
    rw [deviate_rec hi,ih]
    have he : ρ^2+ρ=1 := q_rho
    linear_combination -deviate s A (Gword i) * he

theorem deviate_tile {s : ℕ} (hs : 0 < s) (A : Set Word) (i : ℕ) :
    |deviate s A (Gword (baseIndex s+i))| ≤ 2*s*ρ^i := by
  induction i with
  | zero =>
    rw [Nat.add_zero,pow_zero,mul_one]
    refine (deviate_le _ _ _).trans ?_
    unfold sizeR
    exact_mod_cast guard_short hs
  | succ i ih =>
    rw [←Nat.add_assoc,deviate_falls (Nat.le_add_right _ _),abs_mul,abs_neg,abs_of_pos rho_pos,
      pow_succ',mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih rho_pos.le

theorem fade_pos (s h : ℕ) : 0 < fade s h := pow_pos rho_pos _
theorem fade_le (s h : ℕ) : fade s h ≤ 1 := pow_le_one₀ rho_pos.le rho_lt.le

theorem block_deviation {s : ℕ} (hs : 0 < s) (A : Set Word) (h : ℕ) (m : Bool) :
    |deviate s A (fibBlock h m)| ≤ 2*s*fade s h := by
  rcases le_or_gt h (baseIndex s) with hh|hh
  · rw [fade,Nat.sub_eq_zero_of_le (by omega),pow_zero,mul_one]
    refine (deviate_le _ _ _).trans ?_
    unfold sizeR
    exact_mod_cast (block_short h m).trans ((Gword_prefix hh).length_le.trans (guard_short hs))
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hh
    change h = baseIndex s+1+i at hi
    subst h
    rw [fade,Nat.add_sub_cancel_left]
    cases m with
    | false =>
      rw [show baseIndex s+1+i=baseIndex s+i+1 by omega]
      exact deviate_tile hs A i
    | true =>
      rw [show baseIndex s+1+i=baseIndex s+(i+1) by omega]
      exact (deviate_tile hs A (i+1)).trans (by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega))
          (by positivity))

theorem render_cost {s : ℕ} (hs : 0 < s) (A : Set Word) (h : ℕ) :
    Costed (fun x => deviate s A (render h x)) (2*s*fade s h) := by
  have hp := fade_pos s h
  constructor
  · positivity
  · intro x
    rcases le_or_gt h (baseIndex s) with hh|hh
    · rw [fade,Nat.sub_eq_zero_of_le (by omega),pow_zero,mul_one]
      refine (deviate_le _ _ _).trans ?_
      unfold sizeR
      exact_mod_cast render_small hs hh x
    · induction x with
      | nil => simp [render_nil,deviate,padded,reads,startsIn,sizeR]
      | cons a x ih =>
        rw [render_cons,deviate_add A _ _ (render_prefix hh x),List.length_cons,Nat.cast_succ,
          mul_add,mul_one,add_comm (_ * (x.length:ℝ))]
        exact (abs_add_le _ _).trans (add_le_add (block_deviation hs A h a) ih)
  · intro x y
    rw [render_append]
    rcases le_or_gt h (baseIndex s) with hh|hh
    · rw [fade,Nat.sub_eq_zero_of_le (by omega),pow_zero,mul_one]
      exact ((deviate_cost hs A).almost _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) s])
    · rw [deviate_add A _ _ (render_prefix hh y),add_sub_cancel_left,sub_self,abs_zero]
      positivity

theorem fibPrefix_bound {s : ℕ} (hs : 0 < s) (A : Set Word) (i : ℕ) {x : Word}
    (hx : x <+: Gword (baseIndex s+i)) : |deviate s A x| ≤ (10-6*ρ^i)*s := by
  have hp : (0:ℝ) < s := by positivity
  have hT : sizeR (guardWord s) ≤ 2*s := by unfold sizeR; exact_mod_cast guard_short hs
  induction i generalizing x with
  | zero =>
    have he : sizeR x ≤ sizeR (guardWord s) := Nat.cast_le.mpr hx.length_le
    rw [pow_zero]
    linarith [deviate_le s A x]
  | succ i ih =>
    have he := pow_le_one₀ rho_pos.le rho_lt.le (n:=i)
    have hw := pow_pos rho_pos i
    have hq := mul_le_mul_of_nonneg_right rho_bounds.2.le hw.le
    rw [←Nat.add_assoc,Gword_next] at hx
    rw [pow_succ']
    rcases prefix_split hx with hl|⟨y,hy,rfl⟩
    · exact (ih hl).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
    have hg := deviate_tile hs A i
    by_cases hl : y.length ≤ (guardWord s).length
    · have hb : sizeR y ≤ sizeR (guardWord s) := Nat.cast_le.mpr hl
      have hh := (deviate_cost hs A).almost (Gword (baseIndex s+i)) y
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hg,abs_le.mp hh,abs_le.mp (deviate_le s A y),
        mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_right hq hp.le]
    have hz : y <+: Gword (baseIndex s+i) := by
      generalize baseIndex s + i = h at hy ⊢
      cases h with
      | zero =>
        have he := hy.length_le
        change y.length ≤ 2 at he
        have h₂ := Gword_long (baseIndex s)
        unfold guardWord at hl
        omega
      | succ h => exact hy.trans (Gword_prefix (Nat.le_succ h))
    have ht : guardWord s <+: y := by
      rcases List.prefix_or_prefix_of_prefix (Gword_prefix (Nat.le_add_right (baseIndex s) i))
        hz with h|h
      · exact h
      · exact False.elim (hl h.length_le)
    rw [deviate_add A _ _ (.inr ht)]
    refine (abs_add_le _ _).trans ?_
    linarith [ih hz,mul_le_mul_of_nonneg_right hq hp.le,mul_pos hw hp]

theorem fibInitial_bound {s : ℕ} (hs : 0 < s) (A : Set Word) (N : ℕ) :
    |deviate s A (fibInitial N)| ≤ 10*s := by
  have hh := fibPrefix_bound hs A N (fibInitial_at (N:=N)
    (h:=baseIndex s+N) (by linarith [Gword_long (baseIndex s+N)]))
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by linarith [pow_pos rho_pos N]) (by positivity))

theorem ordinary_error {s : ℕ} (hs : 0 < s) (A : Set Word) (x : Word) :
    |ordinary s A x - (samples s x:ℝ)*fibLaw s A| ≤ |deviate s A x| + s := by
  have h₁ : (samples s x:ℝ) ≤ sizeR x := Nat.cast_le.mpr (by unfold samples; omega)
  have h₂ : sizeR x ≤ (samples s x:ℝ)+s := by
    unfold sizeR; exact_mod_cast (by unfold samples; omega : x.length ≤ samples s x+s)
  have h₃ := fibLaw_mem s A
  have h₄ := reads_bounds hs A x (guardWord s)
  have h₅ := mul_le_mul_of_nonneg_right h₁ h₃.1
  have h₆ := mul_le_mul_of_nonneg_right h₂ h₃.1
  rw [deviate,padded,abs_le]
  constructor <;> linarith [le_abs_self (reads s A x (guardWord s)-sizeR x*fibLaw s A),
    neg_le_abs (reads s A x (guardWord s)-sizeR x*fibLaw s A),
    mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) s) h₃.2]

theorem empirical_error {s : ℕ} (hs : 0 < s) (A : Set Word) {x : Word} (hx : 2*s ≤ x.length) :
    |empirical s A x-fibLaw s A| ≤ 2*(|deviate s A x| + s)/sizeR x := by
  have hl : (0:ℝ) < sizeR x := Nat.cast_pos.mpr (by omega)
  have hp : (0:ℝ) < samples s x := Nat.cast_pos.mpr (by unfold samples; omega)
  have hh : sizeR x ≤ 2*(samples s x:ℝ) := by
    unfold sizeR; exact_mod_cast (by unfold samples; omega : x.length ≤ 2*samples s x)
  rw [empirical,div_sub' hp.ne',abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (ordinary_error hs A x) hp.le).trans ?_
  rw [div_le_div_iff₀ hp hl,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem fibInitial_limit {s : ℕ} (hs : 0 < s) (A : Set Word) :
    Tendsto (fun N => empirical s A (fibInitial N)) atTop (𝓝 (fibLaw s A)) := by
  refine const_approach ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (22*(s:ℝ)))
  filter_upwards [eventually_ge_atTop (2*s)] with N hN
  refine (empirical_error hs A (x:=fibInitial N) (by rw [fibInitial_length]; exact hN)).trans ?_
  rw [sizeR,fibInitial_length]
  exact div_le_div_of_nonneg_right (by linarith [fibInitial_bound hs A N]) (by positivity)

end RunAppend
