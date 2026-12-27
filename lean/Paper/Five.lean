module

public import Paper.Pascal

@[expose] public section

/-!
# The exact count of fives

A cubic correction in gap counts plus a fixed binomial polynomial recovers
the first four rows left out of the Pascal recurrence.
-/
namespace RunAppend

theorem layer_ok {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n) :
    ok (level .h0 j) ((phase n).tag j) (layer n j) = true :=
  fits_ok (fits_at (phase_holds hn) hd)

private theorem five_add {x y : Word} {t₃ t₄ : Tag}
    (hx : ok .h3 t₃ x = true) (hy : ok .h4 t₄ y = true) (t : Tag) :
    cnt 5 (join (cut3 t) x y) - cnt 5 x =
      cnt 5 y + cnt 5 (cut3 t).insert := by
  have hk : (keep (cut3 t) x).count 5 = x.count 5 := by
    obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp (ok_last hx)
    unfold keep
    rw [List.dropLast_concat]
    split
    · cases t₃ <;> simp [Tag.last]
    · rfl
  have ht : (y.drop (cut3 t).right).count 5 = y.count 5 := by
    obtain ⟨r,v,w,hm,rfl⟩ := find_start
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hy).1).2
    simp [Head.pieces] at hm
    obtain ⟨rfl,rfl⟩ := hm
    cases t <;> simp [cut3,X,plain]
  simp only [cnt,join,List.count_append,hk,ht]
  omega

theorem five_law (s : State) :
    cnt 5 (cut3 (s.tag 2)).insert = indicator s 4 3 ∧
    (bit s.leaf .h4 (s.tag 4) : ℤ) = indicator s 3 4 := by
  cases s with
  | A m s | B m s =>
    match m with
    | 0 | 1 | 2 | _+3 => exact ⟨rfl,rfl⟩
  | C s | D s | E s => exact ⟨rfl,rfl⟩

theorem fourth_fives {n : ℕ} (hn : 12 ≤ n) :
    fourth (countAt 5) n = (J n 4 : ℤ) + n - 8 - hit 3 (n+4) + hit 4 (n+3) := by
  have h := phase_holds hn
  have hd := height_ge n
  have f := five_add (layer_ok hn (j:=3) (by omega)) (layer_ok hn (j:=4) (by omega))
    ((phase n).tag 2)
  rw [fourth,diff,d3 _ _ (by omega),d3 _ _ hn,r3_step hn h]
  change cnt 5 (join _ (layer n 3) (layer n 4)) - cnt 5 (layer n 3) = _
  rw [f,
    (five_law _).1,inc_hit hn h 3 4,inc_hit hn h 4 3,← (five_law _).2]
  have hc := H_closed hn (j:=4) (by decide)
  rw [H_near (by omega)] at hc
  change (layer n 4).count 5 + bit (phase n).leaf .h4 ((phase n).tag 4) =
    J n 4 + (n-8) at hc
  unfold cnt
  omega

theorem small_J_step {n j : ℕ} (hn : 12 ≤ n) (hj : j ≤ 3) :
    (J (n+1) j : ℤ) = J n j + (J n (j+1) : ℤ) + hit 4 (n+3) := by
  have hd := height_ge n
  rw [J_step hn,pulse,ite_eq_left (by omega : j ≤ height n + 3),Nat.cast_add,Nat.cast_add]
  congr 1
  have he : band (n+1) = .C ↔ (W (n+3)).getLast? = some 4 := by
    rw [show n+3=n+1+2 by rfl,band,phase_leaf_C,←phase_later (n:=n+1) (by omega),
      ←last_four (phase_holds (n:=n+1+2) (by omega))]
  simp only [hit,born,he]; split <;> rfl

def third (f : ℕ → ℤ) := diff (diff (diff f))
def main5 (n : ℕ) : ℤ := J n 0

theorem J_third {n : ℕ} (hn : 12 ≤ n) :
    third main5 n = J n 3 + hit 4 (n+3) - hit 4 (n+4) + hit 4 (n+5) := by
  have h₀ := small_J_step hn (j:=0) (by decide)
  have h₁ := small_J_step hn (j:=1) (by decide)
  have h₂ := small_J_step hn (j:=2) (by decide)
  have h₃ := small_J_step (n:=n+1) (by omega) (j:=0) (by decide)
  have h₄ := small_J_step (n:=n+1) (by omega) (j:=1) (by decide)
  have h₅ := small_J_step (n:=n+2) (by omega) (j:=0) (by decide)
  simp only [third,diff,main5,Nat.reduceAdd,Nat.add_assoc] at *
  omega

theorem J_fourth {n : ℕ} (hn : 12 ≤ n) :
    fourth main5 n = J n 4 + 2*hit 4 (n+4) - 2*hit 4 (n+5) + hit 4 (n+6) := by
  change third main5 (n+1) - third main5 n = _
  rw [J_third (by omega),J_third hn,small_J_step hn (by decide)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

def low5 (n : ℕ) : ℤ :=
  countAt 5 n - main5 n + countAt 4 (n+1) + third (countAt 2) (n-1)

theorem low5_fourth {n : ℕ} (hn : 12 ≤ n) : fourth low5 n = (n : ℤ) - 8 := by
  have a := fourth_fives hn
  have b := J_fourth hn
  have c := (even_differences (n+1) (by omega)).2
  have h₀ := (even_differences (n-1) (by omega)).1
  have h₁ := (even_differences n (by omega)).1
  have h₂ := (even_differences (n+1) (by omega)).1
  have h₃ := (even_differences (n+2) (by omega)).1
  have E (f : ℕ → ℤ) (i : ℕ) : fourth f i =
      f (i+4) - 4*f (i+3) + 6*f (i+2) - 4*f (i+1) + f i := by
    simp only [fourth, diff, Nat.add_assoc,Nat.reduceAdd]
    omega
  rw [E] at a b c ⊢
  change third _ _ - third _ _ = _ at h₀ h₁ h₂ h₃
  simp only [low5,Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel,
    show n-1+1=n by omega,show n-1+4=n+3 by omega,
    show n+2-1=n+1 by omega,show n+3-1=n+2 by omega,
    show n+4-1=n+3 by omega] at *
  omega

theorem fourth_eval (f : ℕ → ℤ) (n : ℕ) : fourth f n =
    f (n+4) - 4*f (n+3) + 6*f (n+2) - 4*f (n+1) + f n := by
  simp only [fourth,diff,Nat.add_assoc,Nat.reduceAdd]
  omega

theorem fourth_unique {a : ℕ} {f g : ℕ → ℤ}
    (base : ∀ n, a ≤ n → n < a+4 → f n = g n)
    (step : ∀ n, a ≤ n → fourth f n = fourth g n)
    (n : ℕ) (hn : a ≤ n) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < a+4
    · exact base n hn h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    specialize step k (by omega)
    rw [fourth_eval,fourth_eval,ih k (by omega) (by omega),
        ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),
        ih (k+3) (by omega) (by omega)] at step
    rw [Nat.add_comm 4]
    omega

def poly5 (n : ℕ) : ℤ :=
  let b := n-8
  1 + 4*(b.choose 1 : ℤ) + 3*(b.choose 2 : ℤ) + 2*(b.choose 3 : ℤ) + b.choose 5

theorem poly5_fourth (n : ℕ) (hn : 8 ≤ n) : fourth poly5 n = (n : ℤ) - 8 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk; subst n
  rw [fourth_eval]
  simp only [poly5,Nat.add_assoc,Nat.reduceAdd]
  rw [show k+12-8=k+4 by omega,show k+11-8=k+3 by omega,show k+10-8=k+2 by omega,
    show k+9-8=k+1 by omega, Nat.add_sub_cancel]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem base_low5 : ∀ i : Fin 8, low5 (8+i.val) = poly5 (8+i.val) := by
  decide +kernel

/-- The count of 5s equals a sum over the dyadic scales, a fixed polynomial
and two corrections already determined by the even counts. -/
theorem five_exact (n : ℕ) (hn : 8 ≤ n) :
    countAt 5 n = main5 n + poly5 n - countAt 4 (n+1) - third (countAt 2) (n-1) := by
  have base (i : ℕ) (hi : 8 ≤ i) (hlt : i < 16) : low5 i = poly5 i := by
    have h := base_low5 ⟨i-8,by omega⟩
    simpa only [Nat.add_sub_of_le hi] using h
  have h : low5 n = poly5 n := by
    by_cases h : n < 12
    · exact base n hn (by omega)
    · exact fourth_unique (a:=12) (fun i hi hlt => base i (by omega) hlt)
        (fun i hi => (low5_fourth hi).trans (poly5_fourth i (by omega)).symm) n (by omega)
  unfold low5 at h
  omega

end RunAppend
