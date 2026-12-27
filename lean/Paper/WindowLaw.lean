module

public import Paper.FibLaw

@[expose] public section

/-! The model really is the code of the binary Fibonacci substitution.
The empirical and limiting event functions are probability laws supported
on a finite set of words of the requested length. -/
open Finset
noncomputable section
namespace RunAppend

theorem render_iterate (h : ℕ) (w : Binary) : render h w = encode (substF^[h] w) := by
  induction h generalizing w with
  | zero => exact render_zero _
  | succ h ih => rw [←render_step,ih,Function.iterate_succ_apply]

theorem model_code (h : ℕ) : Gword h = encode (substF^[h] [true]) := by
  rw [←render_iterate,render_cons,render_nil,List.append_nil,Gword]

theorem model_tiles :
    substF [true] = [true,false] ∧ substF [false] = [true] ∧
    encode [true] = [1,3] ∧ encode [false] = [1,1] := by decide

structure LawOn (s : ℕ) (μ : Set Word → ℝ) : Prop where
  nonnegative : ∀ A, 0 ≤ μ A
  total : μ Set.univ = 1
  disjoint : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B
  supported : ∃ S : Finset Word, (∀ w ∈ S, List.length w = s) ∧
    ∀ A, μ A = μ (A ∩ ↑S)

def supportWords (s : ℕ) (x : Word) (j : ℕ) : Finset Word := (range j).image (window x s)

theorem support_length {s j : ℕ} {x : Word} (hj : j+s ≤ x.length+1)
    {w : Word} (hw : w ∈ supportWords s x j) : w.length = s := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  have := mem_range.mp hi
  rw [window,List.length_take,List.length_drop,min_eq_left (by omega)]

theorem starts_disjoint (s : ℕ) (x : Word) (j : ℕ) {A B : Set Word} (hd : Disjoint A B) :
    startsIn s (A ∪ B) x j = startsIn s A x j + startsIn s B x j := by
  rw [startsIn,startsIn,startsIn,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ha : window x s i ∈ A
  · have hb := Set.disjoint_left.mp hd ha
    rw [test_true _ (Or.inl ha),test_true _ ha,test_false _ hb,add_zero]
  by_cases hb : window x s i ∈ B
  · rw [test_true _ (Or.inr hb),test_false _ ha,test_true _ hb,zero_add]
  rw [test_false _ (by simp [ha,hb]),test_false _ ha,test_false _ hb,zero_add]

theorem starts_all (s : ℕ) (x : Word) (j : ℕ) : startsIn s Set.univ x j = j := by
  simp [startsIn,testWord]

theorem starts_support {s j : ℕ} {x : Word} {S : Finset Word}
    (h : supportWords s x j ⊆ S) (A : Set Word) :
    startsIn s A x j = startsIn s (A ∩ ↑S) x j := by
  refine sum_congr rfl fun i hi => ?_
  have hm : window x s i ∈ S := h (mem_image.mpr ⟨i,hi,rfl⟩)
  by_cases ha : window x s i ∈ A
  · rw [test_true _ ha,test_true (A ∩ ↑S) (x:=window x s i) ⟨ha,hm⟩]
  · rw [test_false _ ha,test_false (A ∩ ↑S) (x:=window x s i) (fun hh => ha hh.1)]

theorem empirical_law {s : ℕ} {x : Word} (hs : s ≤ x.length) :
    LawOn s (fun A => empirical s A x) := by
  refine ⟨fun A => (empirical_mem _ _ _).1,?_,?_,?_⟩
  · have hh : 0 < samples s x := by unfold samples; omega
    rw [empirical,ordinary,starts_all,div_self (by positivity)]
  · intro A B hd
    simp only [empirical,ordinary,starts_disjoint _ _ _ hd,add_div]
  · refine ⟨supportWords s x (samples s x),fun w hw => support_length ?_ hw,?_⟩
    · unfold samples; omega
    · intro A
      rw [empirical,empirical,ordinary,ordinary,starts_support (Finset.Subset.refl _) A]

theorem fibLaw_probability (s : ℕ) : LawOn s (fibLaw s) := by
  refine ⟨fun A => (fibLaw_mem _ _).1,?_,?_,?_⟩
  · simp only [fibLaw,padded,reads,starts_all]
    exact div_self (mixLength_pos _).ne'
  · intro A B hd
    simp only [fibLaw,padded,reads,starts_disjoint _ _ _ hd]
    ring
  · let g := Gword (baseIndex s+1)
    let t := guardWord s
    let U := supportWords s (g++t) g.length
    let V := supportWords s (t++t) t.length
    have ht : s ≤ t.length := guard_long s
    refine ⟨U ∪ V,?_,?_⟩
    · intro w hw
      rcases mem_union.mp hw with hw|hw
      · exact support_length (by rw [List.length_append]; omega) hw
      · exact support_length (by rw [List.length_append]; omega) hw
    · intro A
      simp only [fibLaw,padded,reads]
      rw [starts_support (show U ⊆ U ∪ V from subset_union_left) A,
        starts_support (show V ⊆ U ∪ V from subset_union_right) A]

end RunAppend
