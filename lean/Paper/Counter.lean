module

public import Paper.Stream

@[expose] public section

/-! Executable counter for the exact histogram. Only this file is needed
for the implementation. Its specification uses the defining words, but
from generation 12 the counter never constructs words or evaluates a
binomial coefficient from scratch. -/
namespace RunAppend.Streaming

/-- One row of the truncated sums. The cutoff is inclusive. -/
structure Row where
  age : ℕ
  cutoff : ℕ
  total : ℕ
  edge : ℕ
  deriving Repr

def Row.step (r : Row) : Row :=
  let b := r.age+1
  ⟨b, r.cutoff, 2*r.total-r.edge,
   if b = r.cutoff then 1 else b*r.edge/(b-r.cutoff)⟩

def rowAt (n k : ℕ) : Row :=
  ⟨n-birth k,2^k+1,chunk n 0 k,(n-birth k).choose (2^k+1)⟩

theorem next_edge (b m : ℕ) :
    (if b+1 = m then 1 else (b+1)*b.choose m/(b+1-m)) = (b+1).choose m := by
  rcases lt_trichotomy (b+1) m with h|h|h
  · rw [ite_eq_right h.ne,Nat.choose_eq_zero_of_lt h,Nat.sub_eq_zero_of_le h.le,Nat.div_zero]
  · rw [ite_eq_left h,h,Nat.choose_self]
  · rw [ite_eq_right h.ne',←edge_stream,Nat.mul_div_cancel_left _ (by omega)]

theorem rowAt_step {n k : ℕ} (h : birth k ≤ n) :
    (rowAt n k).step = rowAt (n+1) k := by
  have he := parts_stream (n-birth k) (2^k+1)
  change parts (n-birth k+1) (2^k+2)+(n-birth k).choose (2^k+1) =
    2*parts (n-birth k) (2^k+2) at he
  unfold rowAt chunk
  rw [show n+1-birth k=n-birth k+1 by omega]
  change Row.mk _ _ _ (if n-birth k+1=2^k+1 then 1 else
      (n-birth k+1)*(n-birth k).choose (2^k+1)/(n-birth k+1-(2^k+1))) = _
  rw [next_edge]
  exact congrArg (fun a => Row.mk (n-birth k+1) (2^k+1) a ((n-birth k+1).choose (2^k+1)))
    (show 2*parts (n-birth k) (2^k+2)-(n-birth k).choose (2^k+1) =
      parts (n-birth k+1) (2^k+2) by omega)

def rowsAt (n : ℕ) : List Row :=
  (List.range (epoch n-2)).map (fun i => rowAt n (i+3))

def rowSum (rows : List Row) := (rows.map Row.total).sum

theorem sum_spec (n : ℕ) : rowSum (rowsAt n) = J n 0 := by
  unfold rowSum rowsAt J
  generalize epoch n - 2 = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,
      ih,Finset.sum_range_succ]
    simp [rowAt]

/-- At time n = a_k + x the clock stores m = 2^k and x. -/
structure Clock where
  m : ℕ
  x : ℕ
  deriving Repr

def clockAt (n : ℕ) : Clock := ⟨2^epoch n, n-birth (epoch n)⟩

def Clock.step (u : Clock) : Clock :=
  if u.x = u.m then ⟨2*u.m,0⟩ else ⟨u.m,u.x+1⟩

def Clock.nextRows (u : Clock) (rows : List Row) :=
  let old := rows.map Row.step
  if u.x = u.m then old ++ [⟨0,2*u.m+1,1,0⟩] else old

theorem epoch_unique {n k : ℕ} (h : 12 ≤ n) (hl : birth k ≤ n)
    (hr : n < birth (k+1)) : epoch n = k := by
  obtain ⟨_,h₁,h₂⟩ := clock h
  rcases lt_trichotomy (epoch n) k with h|h|h
  · exact False.elim (h₂.not_ge ((birth_mono h).trans hl))
  · exact h
  · exact False.elim (hr.not_ge ((birth_mono h).trans h₁))

theorem advance_rows {n : ℕ} (hn : 12 ≤ n) :
    (clockAt n).step = clockAt (n+1) ∧
    (clockAt n).nextRows (rowsAt n) = rowsAt (n+1) := by
  obtain ⟨hk,hl,hr⟩ := clock hn
  rw [next_birth] at hr
  have hold : (rowsAt n).map Row.step =
      (List.range (epoch n-2)).map (fun i => rowAt (n+1) (i+3)) := by
    rw [rowsAt,List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    exact rowAt_step ((birth_mono (by omega : i+3 ≤ epoch n)).trans hl)
  unfold clockAt
  dsimp only [Clock.step,Clock.nextRows]
  rw [hold]
  by_cases he : n - birth (epoch n) = 2^epoch n
  · have hb : n+1 = birth (epoch n+1) := by rw [next_birth]; omega
    have h := epoch_unique (by omega : 12 ≤ n+1) hb.ge
      (hb.trans_lt (birth_strict (Nat.lt_succ_self _)))
    rw [ite_eq_left he,ite_eq_left he,rowsAt,h,show epoch n+1-2=epoch n-2+1 by omega,
      List.range_succ,List.map_append,List.map_singleton,show epoch n-2+3=epoch n+1 by omega]
    simp [hb,rowAt,chunk,parts_zero,pow_succ,mul_comm]
  · have h := epoch_unique (by omega : 12 ≤ n+1) (by omega : birth (epoch n) ≤ n+1)
      (by rw [next_birth]; omega)
    rw [ite_eq_right he,ite_eq_right he,rowsAt,h,show n+1-birth (epoch n)=n-birth (epoch n)+1 by omega]
    exact ⟨rfl,rfl⟩


def Clock.born (u : Clock) : ℤ := if u.x = u.m then 1 else 0
def Clock.two (u : Clock) : ℤ := if u.x+1 = u.m then 1 else 0
def Clock.four (u : Clock) : ℤ :=
  (if u.x%2 = 1 ∧ u.x+1 < u.m then 1 else 0) + u.two - u.born

theorem clock_flags {n : ℕ} (hn : 12 ≤ n) :
    (clockAt n).born = birthHit (n+1) ∧
    (clockAt n).two = fourth (countAt 2) n ∧
    (clockAt n).four = fourth (countAt 4) n := by
  obtain ⟨hk,hl,hr⟩ := clock hn
  rw [next_birth] at hr
  have he := block_hits (x:=n-birth (epoch n)) hk (by omega)
  rw [Nat.add_sub_of_le hl] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨h₄,h₅⟩ := even_differences n (by omega)
  rw [birthHit,ite_eq_left (by omega : 12 ≤ n+1),show n+1+2=n+3 by omega,h₄,h₅,h₁,h₂,h₃]
  exact ⟨rfl,rfl,rfl⟩

theorem marked_odd {n : ℕ} (hn : 12 ≤ n) : markedEnd (n+1) = (clockAt n).x % 2 := by
  obtain ⟨hk,hl,hr⟩ := clock hn
  rw [next_birth] at hr
  unfold markedEnd
  change _ = (n-birth (epoch n)) % 2
  by_cases hx : birth (epoch n) = n
  · obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (show epoch n ≠ 0 by omega)
    rw [hk'] at hx
    have h : 2 ≤ k := by
      by_contra! h
      rw [show k=1 by omega] at hx
      norm_num [birth] at hx
      omega
    have he : n+1 = 2^k+k+5+2^k := by rw [next_birth,birth] at hx; omega
    rw [he,ending_block k _ h le_rfl,hk',←hx]
    simp
  · have he : n+1 = 2^(epoch n)+epoch n+5+(n-birth (epoch n)-1) := by
      unfold birth at *; omega
    rw [he,ending_block _ _ hk (by omega)]
    by_cases hz : n-birth (epoch n)-1 = 0
    · simp [hz]; omega
    · have ht : n-birth (epoch n)-1 < 2^epoch n := by omega
      by_cases hp : (n-birth (epoch n)-1)%2 = 0 <;> simp [hz,ht,hp] <;> omega

structure History where
  current : ℤ
  prev : ℤ
  prev2 : ℤ
  prev3 : ℤ
  prev4 : ℤ
  deriving Repr

def history (f : ℕ → ℤ) (n : ℕ) : History :=
  ⟨f n,f (n-1),f (n-2),f (n-3),f (n-4)⟩

def History.push (u : History) (v : ℤ) : History :=
  ⟨v,u.current,u.prev,u.prev2,u.prev3⟩

theorem history_step (f : ℕ → ℤ) (n : ℕ) :
    (history f n).push (f (n+1)) = history f (n+1) := by
  simp [history,History.push]

def correction (n : ℕ) (hit : ℤ) (i f : History) :=
  baseHit (n+1) - hit + 2*i.current + i.prev + i.prev3 +
    3*f.current - 2*f.prev - 2*f.prev2 + 3*f.prev3 - f.prev4

theorem correction_step {n : ℕ} (hn : 12 ≤ n) :
    correction n (birthHit (n+1)) (history birthHit n) (history error5 n) = error5 (n+1) := by
  have he := filter5_identity (n+1)
  simp only [filter5,impulses,delay,ite_eq_left (show 1 ≤ n+1 by omega),
    ite_eq_left (show 2 ≤ n+1 by omega),ite_eq_left (show 3 ≤ n+1 by omega),
    ite_eq_left (show 4 ≤ n+1 by omega),ite_eq_left (show 5 ≤ n+1 by omega),
    show n+1-1=n by omega,show n+1-2=n-1 by omega,show n+1-3=n-2 by omega,
    show n+1-4=n-3 by omega,show n+1-5=n-4 by omega] at he
  simp only [correction,history]
  omega

structure Table where
  val : ℤ
  first : ℤ
  next : ℤ
  last : ℤ
  deriving Repr

def table (f : ℕ → ℤ) (n : ℕ) : Table := ⟨f n,diff f n,second f n,third f n⟩

def Table.step (t : Table) (change : ℤ) : Table :=
  ⟨t.val+t.first,t.first+t.next,t.next+t.last,t.last+change⟩

theorem table_step (f : ℕ → ℤ) (n : ℕ) :
    (table f n).step (fourth f n) = table f (n+1) := by
  simp only [table,Table.step,second,third,fourth,diff,Table.mk.injEq]
  omega


structure Registers where
  n : ℕ
  phase : Clock
  rows : List Row
  events : History
  errors : History
  twos : Table
  fours : Table
  threes : ℤ
  bonds : ℕ
  len : ℤ
  following : ℤ
  deriving Repr

def initial : Registers :=
  ⟨12,⟨4,3⟩,[],⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,
    ⟨50,16,5,1⟩,⟨23,18,8,2⟩,16,4,260,416⟩

def Registers.fives (s : Registers) : ℤ := rowSum s.rows + s.errors.current

def Registers.step (s : Registers) : Registers :=
  let u := s.phase
  let rows := u.nextRows s.rows
  let f := correction s.n u.born s.events s.errors
  let d₅ := (rowSum rows : ℤ) + f - s.fives
  let d₂ := s.twos.first
  let d₄ := s.fours.first
  let p := s.bonds + u.x%2
  let len := s.following+s.len-2*d₅+d₂-d₄-p
  let d₃ := (2*s.len-s.following-d₂-3*d₄-4*d₅)/2
  ⟨s.n+1,u.step,rows,s.events.push u.born,s.errors.push f,
    s.twos.step u.two,s.fours.step u.four,s.threes+d₃,p,s.following,len⟩

/-- The reference state is defined using the original words. -/
def registers (n : ℕ) : Registers :=
  ⟨n,clockAt n,rowsAt n,history birthHit n,history error5 n,
    table (countAt 2) n,table (countAt 4) n,countAt 3 n,score n,L n,L (n+1)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem initial_correct : initial = registers 12 := by
  unfold initial registers
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := stream_seed
  rw [h₁,show 12+1=13 by rfl,h₂,h₃,h₄,table,table,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂]
  rfl

theorem five_count (n : ℕ) :
    (rowSum (rowsAt n):ℤ) + error5 n = countAt 5 n := by
  rw [sum_spec,error5,main5,add_sub_cancel]

theorem advance {n : ℕ} (hn : 12 ≤ n) : (registers n).step = registers (n+1) := by
  obtain ⟨hc,hr⟩ := advance_rows hn
  obtain ⟨hb,ht,hf⟩ := clock_flags hn
  have h₅ : (registers n).fives = countAt 5 n := five_count n
  have hp := score_step hn
  rw [marked_odd hn] at hp
  obtain ⟨hl,h₃⟩ := stream_step hn
  have hthree : countAt 3 n + (2*(L n:ℤ) - L (n+1) - diff (countAt 2) n -
      3*diff (countAt 4) n - 4*diff (countAt 5) n)/2 = countAt 3 (n+1) := by
    rw [←h₃,diff]
    omega
  unfold Registers.step
  simp only [h₅]
  unfold registers
  dsimp only
  rw [hc,hr,hb,ht,hf,history_step,correction_step hn,history_step,table_step,table_step,
    five_count,←hp]
  exact congrArg₂ (fun t l => Registers.mk (n+1) (clockAt (n+1)) (rowsAt (n+1))
    (history birthHit (n+1)) (history error5 (n+1))
    (table (countAt 2) (n+1)) (table (countAt 4) (n+1)) t (score (n+1)) (L (n+1)) l)
    hthree hl.symm

/-- The state at generation `12+i`. -/
def run (i : ℕ) := Nat.repeat Registers.step i initial

theorem run_step (i : ℕ) : run (i+1) = (run i).step := rfl

theorem state_correct (i : ℕ) : run i = registers (12+i) := by
  induction i with
  | zero => exact initial_correct
  | succ i ih =>
    rw [run_step,ih,advance (by omega),Nat.add_assoc]

/-- The output order is length, number of ones, ..., number of fives. -/
abbrev Histogram := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def Registers.read (s : Registers) : Histogram :=
  let a := s.twos.val
  let b := s.fours.val
  let c := s.fives
  (s.len,s.len-a-s.threes-b-c,a,s.threes,b,c)

def direct (n : ℕ) : Histogram :=
  (L n,countAt 1 n,countAt 2 n,countAt 3 n,countAt 4 n,countAt 5 n)

def histogram (n : ℕ) : Histogram :=
  if n < 12 then direct n else (run (n-12)).read

theorem histogram_correct (n : ℕ) :
    histogram n = (↑(L n),countAt 1 n,countAt 2 n,countAt 3 n,countAt 4 n,countAt 5 n) := by
  unfold histogram
  split
  · rfl
  next h =>
    rw [state_correct,Nat.add_sub_of_le (by omega : 12 ≤ n)]
    have he : (registers n).fives = countAt 5 n := five_count n
    simp only [Registers.read,he]
    simp only [registers,table,Prod.mk.injEq,and_true,true_and]
    have := histogram_eq n
    omega

end RunAppend.Streaming

namespace RunAppend.Streaming

/-- Each row has four integer fields. The remaining fields number 25. -/
def Registers.fieldCount (s : Registers) := 25 + 4*s.rows.length

/-- Counts applications of `Row.step` when reaching generation `12+i`. -/
def rowUpdates (i : ℕ) := ∑ j ∈ Finset.range i, (run j).rows.length

theorem row_count (i : ℕ) :
    (run i).rows.length = epoch (12+i)-2 ∧ (run i).rows.length ≤ Nat.log 2 (12+i) := by
  simp only [state_correct,registers,rowsAt,List.length_map,List.length_range]
  have := epoch_le_log (n:=12+i) (by omega)
  exact ⟨trivial,by omega⟩

theorem resources (i : ℕ) :
    (run i).fieldCount ≤ 25 + 4*Nat.log 2 (12+i) ∧
    rowUpdates i ≤ i*Nat.log 2 (12+i) := by
  constructor
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (row_count i).2) _
  · have h := Finset.sum_le_card_nsmul (Finset.range i)
      (fun j => (run j).rows.length) (Nat.log 2 (12+i)) fun j hj =>
      (row_count j).2.trans (Nat.log_mono_right (Nat.add_le_add_left (Finset.mem_range.mp hj).le 12))
    simpa only [rowUpdates,Finset.card_range,smul_eq_mul] using h

end RunAppend.Streaming

namespace RunAppend.Streaming

/- An exact check of the generation in Chaffin's 2019 report. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem generation_65 :
    ((↑(L 65),countAt 1 65,countAt 2 65,countAt 3 65,countAt 4 65,countAt 5 65) : Histogram) =
    (10228800161220,7234809810295,68255,2374506729089,159640,619483393941) := by
  rw [←histogram_correct]
  decide +kernel

end RunAppend.Streaming
