module

public import Paper.ErrorCurve

@[expose] public section

/-! A simultaneous upper bound for every event and lower bound for
the event of seeing a five. The two bounds survive splicing. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
