module

public import Paper.Edits

@[expose] public section

/-! Pairing the rows above level five. Whole runs alternate between
single marks and strings of ones. Their lengths have odd parity except
possibly at the very end. -/
namespace RunAppend

def tidy (v : Word) : Prop :=
  ∀ (t : Word) (a : ℕ) (s : Word), v = t ++ a::s →
    a = 1 ∨ a = 3 ∨ a = 5 ∨ (a = 4 ∧ s = [])

theorem tidy.sub {v t s : Word} (h : tidy (t ++ v ++ s)) : tidy v := by
  intro w a r hv
  have he := h (t ++ w) a (r ++ s) (by rw [hv]; simp)
  rcases he with ha|ha|ha|⟨ha,hr⟩
  · exact .inl ha
  · exact .inr (.inl ha)
  · exact .inr (.inr (.inl ha))
  · exact .inr (.inr (.inr ⟨ha,by simp at hr; exact hr.1⟩))

theorem tidy.prefix {x v : Word} (h : tidy x) (hp : v <+: x) : tidy v := by
  obtain ⟨s,rfl⟩ := hp
  exact tidy.sub (t:=[]) (s:=s) h

theorem level_high (j : ℕ) (hj : 6 ≤ j) : level .h0 j = .ev ∨ level .h0 j = .od := by
  induction hj with
  | refl => exact .inl rfl
  | step _ ih =>
    rw [level_step]
    rcases ih with h|h
    · rw [h]; exact .inr rfl
    · rw [h]; exact .inl rfl

theorem tidy_layer {n j : ℕ} (hn : 12 ≤ n) (hj : 6 ≤ j) (hd : j ≤ height n) :
    tidy (layer n j) := by
  have hz := layer_valid hn hd
  obtain ⟨h₂,h₄⟩ := layer_rare hn (by omega) hd
  have h₀ : (layer n j).count 2 = 0 := by
    rcases level_high j hj with h|h <;> rw [h₂,h] <;> rfl
  intro t a s he
  have ha := valid_digit hz (show a ∈ layer n j by rw [he]; simp)
  have hne : a ≠ 2 := by
    intro e; subst a
    rw [he,List.count_append,List.count_cons_self] at h₀; omega
  by_cases h : a = 4
  · subst a
    have ht : (phase n).tag j = .e := by
      rw [he,List.count_append,List.count_cons_self,num4] at h₄
      split at h₄ <;> first | assumption | omega
    have hl := ok_last (layer_ok hn hd)
    rw [he,ht] at hl
    have hs : s = [] := by
      by_contra hs
      have he' : s.getLast? = some 4 := by
        rw [List.getLast?_append,List.getLast?_cons_of_ne_nil hs] at hl
        rw [List.getLast?_eq_some_getLast hs] at hl ⊢
        exact hl
      obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp he'
      rw [he,List.count_append,List.count_cons_self,List.count_append,ht] at h₄
      simp [num4] at h₄
      omega
    exact .inr (.inr (.inr ⟨rfl,hs⟩))
  omega

def startsAs (e : Bool) (x : Word) : Prop :=
  ∀ (a : ℕ) (t : Word), x=a::t → e = decide (a ≠ 1)

theorem starts_some (x : Word) : ∃ e, startsAs e x := by
  cases x with
  | nil => exact ⟨true,by simp [startsAs]⟩
  | cons a x =>
    refine ⟨decide (a ≠ 1),?_⟩
    intro b s he
    cases he; rfl

theorem peel {e : Bool} {x : Word} {a k : ℕ} (h : startsAs e (List.replicate (k+1) a ++ x))
    (hne : x.head? ≠ some a) (hb : bonds (List.replicate (k+1) a ++ x) = 0) :
    e = decide (a ≠ 1) ∧ (a ≠ 1 → k = 0) ∧ startsAs (!e) x ∧ bonds x = 0 := by
  have he := h a (List.replicate k a ++ x) (by rw [List.replicate_succ,List.cons_append])
  have hk : a ≠ 1 → k = 0 := by
    intro ha
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,bonds] at hb
      simp [charge,ha] at hb
  rw [List.replicate_succ',List.append_assoc,List.singleton_append,bonds_cut] at hb
  refine ⟨he,hk,?_,?_⟩
  · intro b t ht
    subst x
    rw [bonds] at hb
    simp only [List.head?_cons,ne_eq,Option.some.injEq] at hne
    rw [he]
    unfold charge at hb
    by_cases ha : a = 1
    · simp [ha] at hne ⊢
      exact hne
    · have : b = 1 := by split_ifs at hb <;> omega
      simp [ha,this]
  · cases x with
    | nil => rfl
    | cons b x => rw [bonds] at hb; omega

def junk : Word → ℕ
  | [] => 0
  | a::x => (if a=1 ∨ a=3 then 0 else 1) + junk x

theorem junk_append (x y : Word) : junk (x++y) = junk x + junk y := by
  induction x with
  | nil => simp [junk]
  | cons a x ih => rw [List.cons_append,junk,ih,junk,Nat.add_assoc]

theorem junk_eq {x : Word} (h : valid x = true) : junk x = x.count 2+x.count 4+x.count 5 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    specialize ih (valid_pop h)
    obtain ⟨ha,hb⟩ := valid_digit h List.mem_cons_self
    interval_cases a <;> simp [junk] <;> omega

def segment (e : Bool) (a k : ℕ) : Word :=
  if e then a::List.replicate (k+1) 1 else List.replicate (k+1) 1 ++ [a]

def chord (e : Bool) (k : ℕ) : Word :=
  if e then [1,k+1] else [k+1,1]

structure Link (e : Bool) (x v : Word) : Prop where
  follow : ∀ t, pairs (x ++ t) = pairs x ++ pairs t
  next : ∀ t, pairs (v ++ t) = pairs v ++ pairs t
  give : Edits (2*junk x) x (place e (pairs x))
  send : Edits (v.count 5) (pairs x) (morph e (pairs v))

theorem segment_mark {a : ℕ} (ha : a ≠ 1) :
    Edits (2 * (if a=1 ∨ a=3 then 0 else 1)) [a] [3] := by
  by_cases h : a=3
  · subst a; exact Edits.same _
  · simp [h,ha]
    exact Edits.short (by simp)

theorem segment_link (e : Bool) {a k : ℕ} (ha : a ≠ 1) (hk : k=0 ∨ k=2 ∨ k=4) :
    Link e (segment e a k) (chord e k) := by
  constructor
  · intro t
    rcases hk with rfl|rfl|rfl <;> cases e <;>
      simp [segment,List.replicate_succ,pairs,ha]
  · intro t; cases e <;> simp [chord,pairs]
  · have hh := segment_mark ha
    simp [ha] at hh
    rcases hk with rfl|rfl|rfl <;> cases e <;>
      simp [segment,List.replicate_succ,pairs,junk,ha,place,tile]
    · exact hh.before [1]
    · exact hh.after [1]
    · exact hh.before [1,1,1]
    · exact hh.after [1,1,1]
    · exact hh.before [1,1,1,1,1]
    · exact hh.after [1,1,1,1,1]
  · rcases hk with rfl|rfl|rfl <;> cases e <;>
      simp [segment,chord,List.replicate_succ,pairs,ha,morph,substTile]
    · exact Edits.same _
    · exact Edits.same _
    · exact Edits.same _
    · exact Edits.same _
    · exact Edits.replace [] [false] [] [false,true]
    · exact Edits.replace [true,false] [false] [] []

structure Paired (e : Bool) (x v : Word) : Prop where
  give : Edits (16+2*junk x) x (place e (pairs x))
  send : Edits (16+v.count 5) (pairs x) (morph e (pairs v))

theorem Paired.short {x v : Word} (hx : x.length ≤ 8) (hv : v.length ≤ 2) (e : Bool) :
    Paired e x v := by
  constructor
  · apply Edits.short
    rw [place_length,pairs_length]; omega
  · apply Edits.short
    have := morph_length e (pairs v)
    rw [pairs_length] at this
    rw [pairs_length]; omega

theorem Paired.join {x y v w : Word} {e : Bool} (h : Link e x v) (g : Paired e y w) :
    Paired e (x ++ y) (v ++ w) := by
  constructor
  · rw [h.follow,place_append,junk_append]
    exact (h.give.join g.give).slack (by omega)
  · rw [h.follow,h.next,morph_append,List.count_append]
    exact (h.send.join g.send).slack (by omega)

theorem grouped_pair {x v : Word} {e : Bool} (hg : Grouped x v)
    (hx : startsAs e x) (hb : bonds x = 0) (hv : tidy v) : Paired e x v := by
  cases hg with
  | nil => exact Paired.short (by simp) (by simp) _
  | @cons t r a k ha hg =>
    obtain ⟨he,hk,ht,hb'⟩ := peel hx ha hb
    have hv₁ := hv [] (k+1) r rfl
    cases hg with
    | nil =>
      exact Paired.short (by rw [List.length_append,List.length_replicate,List.length_nil]; omega)
        (by simp) _
    | @cons s u b l hb₂ hs =>
      obtain ⟨he',hl,ht',hb''⟩ := peel ht hb₂ hb'
      rw [Bool.not_not] at ht'
      have hv₂ := hv [k+1] (l+1) u rfl
      have hv₃ : tidy u := tidy.sub (t:=[k+1,l+1]) (s:=[]) (by simpa)
      have hrest := grouped_pair hs ht' hb'' hv₃
      have hk' : k=0 ∨ k=2 ∨ k=4 := by
        rcases hv₁ with h|h|h|h <;> simp at h <;> omega
      by_cases h : a = 1
      · subst a
        simp at he
        subst e
        have hu : b ≠ 1 := by simpa using he'.symm
        obtain rfl := hl hu
        have hh := Paired.join (segment_link false hu hk') hrest
        simpa only [List.replicate_zero,Nat.zero_add,List.replicate_succ,segment,chord,Bool.false_eq_true,ite_false,List.append_assoc,
          List.singleton_append,List.cons_append,List.nil_append] using hh
      · have h' : e = true := by simpa [h] using he
        rw [h'] at he' hrest ⊢
        have hu : b = 1 := by simpa using he'.symm
        subst b
        obtain rfl := hk h
        by_cases hu : l+1=4
        · have hy : u = [] := by rcases hv₂ with t|t|t|t <;> first | omega | exact t.2
          have hl' := hs.total
          rw [hy,List.sum_nil] at hl'
          exact Paired.short (by simp only [List.length_append,List.length_replicate]; omega)
            (by simp [hy]) _
        · have hl' : l=0 ∨ l=2 ∨ l=4 := by omega
          have hh := Paired.join (segment_link true h hl') hrest
          simpa only [List.replicate_zero,Nat.zero_add,List.replicate_succ,segment,chord,ite_true,List.append_assoc,List.singleton_append,List.cons_append,
            List.nil_append] using hh
termination_by v.length
decreasing_by simp_all only [List.length_cons]; omega

theorem coded_step {n j : ℕ} (hn : 12 ≤ n) (hj : 6 ≤ j) (hd : j < height n)
    {u : Word} (hu : u <+: layer n j) :
    ∃ (v : Word) (x : Binary), v <+: layer n (j+1) ∧
      Edits (30 + 2*J n j) u (encode x) ∧
      Edits (30 + J n (j+1)) x (substF (pairs v)) ∧
      Edits 3 x (pairs u) := by
  obtain ⟨s,v,hs,hl,hv,hg⟩ := layer_project hn hd hu
  obtain ⟨e,he⟩ := starts_some s
  have hz : bonds s = 0 := Nat.eq_zero_of_le_zero
    ((prefix_bonds (hs.trans hu)).trans_eq (bonds_zero hn (by omega) hd.le))
  have h := grouped_pair hg he hz ((tidy_layer hn (by omega) hd).prefix hv)
  have h₂ := (Edits.of_prefix hs hl).symm.thenDo (h.give.thenDo (place_switch _ _))
  have h₃ := h.send.thenDo (morph_switch _ _)
  refine ⟨v,pairs s,hv,h₂.slack ?_,h₃.slack ?_,pairs_edits hs hl⟩
  · have hxs := hs.trans hu
    have h₄ := (prefix_count hxs 4).trans_eq (layer_rare hn (by omega) hd.le).2
    have h₅ := (prefix_count hxs 5).trans (fives_high hn hj hd.le).1
    have h₀ := (prefix_count hxs 2).trans_eq (layer_rare hn (by omega) hd.le).1
    rw [junk_eq (prefix_valid hxs (layer_valid hn hd.le))]
    unfold num2 at h₀; unfold num4 at h₄
    split_ifs at * <;> omega
  · have := (prefix_count hv 5).trans (fives_high hn (j:=j+1) (by omega) hd).1
    omega

end RunAppend
