import Mathlib.Tactic

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace FiniteDelicate

/-- Only the first n entries represent the finite word. -/
abbrev Word := Nat → Bool
def Free (w : Word) (n : Nat) : Prop :=
  ∀ s p, 0 < p → s+2*p < n → ¬ (∀ j ≤ p, w (s+j) = w (s+p+j))
def dist (x y : Word) : Nat → Nat
  | 0 => 0
  | n+1 => dist x y n + if x n = y n then 0 else 1
def Same (x y : Word) (n : Nat) := ∀ i < n, x i = y i
def Delicate (w : Word) (n k : Nat) :=
  ∀ v, Free v n → dist w v n ≤ k → Same w v n
def mu (w : Word) (i : Nat) := if i%2=0 then w (i/2) else !(w (i/2))
def bar (w : Word) : Word := fun i => !(w i)
def shift (w : Word) (a : Nat) : Word := fun i => w (a+i)

@[simp] theorem mu_e (w : Word) (i : Nat) : mu w (2*i) = w i := by simp [mu]
@[simp] theorem mu_o (w : Word) (i : Nat) : mu w (2*i+1) = !(w i) := by simp [mu, Nat.mul_add_div]

theorem same_zero (a b : Word) (n : Nat) : dist a b n = 0 ↔ Same a b n := by
  induction n with
  | zero => simp [dist, Same]
  | succ n ih =>
    simp only [dist]
    constructor
    · intro h i hi
      by_cases he : a n = b n
      · simp [he] at h
        by_cases e : i=n
        · simpa [e] using he
        · exact ih.mp h i (by omega)
      · simp [he] at h
    · intro h
      have e := h n (by omega)
      have t : Same a b n := fun i hi => h i (by omega)
      simp [e, ih.mpr t]

theorem dist_split (a b : Word) (n m : Nat) :
    dist a b (n+m) = dist a b n + dist (shift a n) (shift b n) m := by
  induction m with
  | zero => simp [dist]
  | succ m ih => simp [dist,ih,shift,Nat.add_assoc]; rfl

theorem dist_congr {a b c : Word} {n} (h : Same a b n) : dist a c n = dist b c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dist,h n (by omega),ih (fun i hi => h i (by omega))]

theorem dist_bar (w v : Word) (n) : dist (bar w) (bar v) n = dist w v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dist,bar,ih]

theorem free_bar {v : Word} {n} (h : Free v n) : Free (bar v) n := by
  intro s p hp hn e
  exact h s p hp hn (fun j hj => by simpa [bar] using e j hj)

theorem free_factor {v : Word} {n} (h : Free v n) (a m : Nat) (hm : a+m ≤ n) :
    Free (shift v a) m := by
  intro s p hp hn e
  exact h (a+s) p hp (by omega) (fun j hj => by simpa [shift,Nat.add_assoc] using e j hj)

theorem delicate_bar {w : Word} {n k} (h : Delicate w n k) : Delicate (bar w) n k := by
  intro v hv hd i hi
  have eq : dist w (bar v) n = dist (bar w) v n := by
    have t := dist_bar w (bar v) n
    have ev : bar (bar v) = v := by funext i; simp [bar]
    simpa only [ev] using t.symm
  have t := h (bar v) (free_bar hv) (by omega) i hi
  simpa [bar,t] using congrArg Bool.not t

theorem dist_mu (w v : Word) (n) : dist (mu w) (mu v) (2*n) = 2*dist w v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [dist,mu_e,mu_o,Bool.not_inj,ih]
    cases he : w n <;> cases hf : v n <;> simp [he,hf] <;> omega

theorem alternating (w : Word) (s p : Nat)
    (h : ∀ i < p, w (s+i+1) = !(w (s+i))) :
    w (s+p) = (if p%2=0 then w s else !(w s)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show s+(p+1)=s+p+1 by omega,h p (by omega),ih (fun i hi => h i (by omega))]
    split_ifs <;> first | omega | simp_all

theorem free_mu {w : Word} {n} (h : Free w n) : Free (mu w) (2*n) := by
  intro s p hp hn e
  by_cases parity : p%2=0
  · let q := p/2
    apply h (s/2) q (by dsimp [q]; omega) (by dsimp [q]; omega)
    intro i hi
    have he := e (2*i) (by dsimp [q] at hi; omega)
    have a : (s+2*i)/2=s/2+i := by omega
    have b : (s+p+2*i)/2=s/2+q+i := by dsimp [q]; omega
    have c : (s+p+2*i)%2=(s+2*i)%2 := by omega
    simp only [mu,a,b,c] at he
    split at he <;> simpa using he
  · have alt : ∀ i < p, mu w (s+i+1) = !(mu w (s+i)) := by
      intro i hi
      have pair (j : Nat) (hj : j%2=0) : mu w (j+1) = !(mu w j) := by
        have je : j=2*(j/2) := by omega
        conv_lhs => rw [je]
        conv_rhs => rw [je]
        simp
      by_cases hi' : (s+i)%2=0
      · exact pair _ hi'
      · have left := e i (by omega)
        have right := e (i+1) (by omega)
        rw [show s+i+1=s+(i+1) by omega,right,left]
        change mu w ((s+p+i)+1) = !(mu w (s+p+i))
        exact pair _ (by omega)
    have v := alternating (mu w) s p alt
    have u := e 0 (by omega)
    simp [parity] at v
    simp at u
    rw [← u] at v
    cases mu w s <;> simp_all

private abbrev No3 (a b c : Bool) := ¬ (a=b ∧ b=c)
private abbrev No5 (a b c d e : Bool) := ¬ (a=c ∧ b=d ∧ c=e)
private abbrev No7 (a b c d e f g : Bool) := ¬ (a=d ∧ b=e ∧ c=f ∧ d=g)
private theorem no3 {w : Word} {n s} (h : Free w n) (hn : s+2<n) :
    No3 (w s) (w (s+1)) (w (s+2)) := by
  rintro ⟨u,v⟩
  apply h s 1 (by decide) (by omega)
  intro j hj
  interval_cases j <;> simp_all [Nat.add_assoc]
private theorem no5 {w : Word} {n s} (h : Free w n) (hn : s+4<n) :
    No5 (w s) (w (s+1)) (w (s+2)) (w (s+3)) (w (s+4)) := by
  rintro ⟨u,v,z⟩
  apply h s 2 (by decide) (by omega)
  intro j hj
  interval_cases j <;> simp_all [Nat.add_assoc]
private theorem no7 {w : Word} {n s} (h : Free w n) (hn : s+6<n) :
    No7 (w s) (w (s+1)) (w (s+2)) (w (s+3)) (w (s+4)) (w (s+5)) (w (s+6)) := by
  rintro ⟨u,v,z,t⟩
  apply h s 3 (by decide) (by omega)
  intro j hj
  interval_cases j <;> simp_all [Nat.add_assoc]

def Pair (w : Word) (i : Nat) := w (2*i) ≠ w (2*i+1)

private theorem seven_left : ∀ a b c d e f g : Bool,
    No3 a b c → No3 b c d → No5 c d e f g → No7 a b c d e f g →
    d ≠ e → f ≠ g → b ≠ c := by decide
private theorem seven_right : ∀ a b c d e f g : Bool,
    No3 e f g → No3 d e f → No5 a b c d e → No7 a b c d e f g →
    a ≠ b → c ≠ d → e ≠ f := by decide

private theorem propagate_right {w : Word} {n} (h : Free w (2*n))
    (start : Pair w 0 ∧ Pair w 1) : ∀ j, j+1<n → Pair w j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _ | j
    · exact start.1
    rcases j with _ | j
    · exact start.2
    have h0 := ih j (by omega) (by omega)
    have h1 := ih (j+1) (by omega) (by omega)
    have hn : 2*j+6 < 2*n := by omega
    apply seven_right (w (2*j)) (w (2*j+1)) (w (2*j+2)) (w (2*j+3))
        (w (2*j+4)) (w (2*j+5)) (w (2*j+6))
    · simpa [Nat.add_assoc] using no3 (s:=2*j+4) h (by omega)
    · simpa [Nat.add_assoc] using no3 (s:=2*j+3) h (by omega)
    · exact no5 h (by omega)
    · exact no7 h hn
    · exact h0
    · exact h1

private theorem propagate_left {w : Word} {n} (h : Free w (2*n))
    (start : Pair w (n-1) ∧ Pair w (n-2)) : ∀ j, 0<j → j<n → Pair w j := by
  intro j hj hn
  suffices aux : ∀ d i, n = i+d+1 → 0 < i → Pair w i by
    exact aux (n-j-1) j (by omega) hj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hd hi
    rcases d with _ | d
    · simpa [show n-1=i by omega] using start.1
    rcases d with _ | d
    · simpa [show n-2=i by omega] using start.2
    have h1 := ih (d+1) (by omega) (i+1) (by omega) (by omega)
    have h2 := ih d (by omega) (i+2) (by omega) (by omega)
    let s := 2*i-1
    have hs : s+1=2*i := by dsimp [s]; omega
    have hend : s+6<2*n := by dsimp [s]; omega
    have goal := seven_left (w s) (w (s+1)) (w (s+2)) (w (s+3))
        (w (s+4)) (w (s+5)) (w (s+6))
        (no3 h (by omega)) (by simpa [Nat.add_assoc] using no3 (s:=s+1) h (by omega))
        (by simpa [Nat.add_assoc] using no5 (s:=s+2) h (by omega)) (no7 h hend)
        (by rw [show s+3=2*(i+1) by omega,show s+4=2*(i+1)+1 by omega]; exact h1)
        (by rw [show s+5=2*(i+2) by omega,show s+6=2*(i+2)+1 by omega]; exact h2)
    simpa [Pair,hs,show s+2=2*i+1 by omega] using goal

private theorem dist_triangle (a b c : Word) (n) :
    dist a c n ≤ dist a b n + dist b c n := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    simp only [dist]
    cases ha : a n <;> cases hb : b n <;> cases hc : c n <;> simp_all <;> omega

private theorem one_site {a b : Word} {n e : Nat}
    (h : ∀ i < n, i ≠ e → a i = b i) : dist a b n ≤ (if e<n then 1 else 0) := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    have t := ih (fun i hi => h i (by omega))
    simp only [dist]
    by_cases he : n=e
    · subst e; simp at t; split_ifs <;> omega
    · have hn := h n (by omega) he
      simp [hn]
      split_ifs at * <;> omega

/-- A window of a doubled word missing at most its first or its last bit
still detects every overlap in the parent. -/
private theorem decode_free {v z : Word} {n lo : Nat} (hv : Free v (2*n))
    (hl : lo ≤ 1)
    (agree : ∀ i, lo ≤ i → i+1 < 2*n+lo → v i = mu z i) : Free z n := by
  intro s p hp hn e
  apply hv (2*s+lo) (2*p) (by omega) (by omega)
  intro j hj
  rw [agree _ (by omega) (by omega),agree _ (by omega) (by omega)]
  have he := e ((lo+j)/2) (by omega)
  have a : (2*s+lo+j)/2 = s+(lo+j)/2 := by omega
  have b : (2*s+lo+2*p+j)/2 = s+p+(lo+j)/2 := by omega
  have c : (2*s+lo+2*p+j)%2=(2*s+lo+j)%2 := by omega
  simp [mu,a,b,c,he]

private theorem pair_mu (w : Word) (i : Nat) : Pair (mu w) i := by
  simp [Pair]
private theorem opposite {a b : Bool} (ne : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem decode {v : Word} {n : Nat} (hv : Free v (2*n)) (hn : 4 ≤ n)
    (seed : (Pair v 0 ∧ Pair v 1) ∨ (Pair v (n-1) ∧ Pair v (n-2))) :
    ∃ z, Free z n ∧ dist v (mu z) (2*n) ≤ 1 := by
  rcases seed with left | right
  · let z : Word := fun j => v (2*j)
    have good := propagate_right hv left
    have ag : ∀ i, i+1 < 2*n → v i = mu z i := by
      intro i hi
      by_cases he : i%2=0
      · have t : 2*(i/2)=i := by omega
        simp [mu,he,z,t]
      · have t : 2*(i/2)+1=i := by omega
        have h := opposite (good (i/2) (by omega))
        simpa [mu,he,z,t] using h
    refine ⟨z,decode_free (lo:=0) hv (by decide) (fun i _ hi => ag i (by omega)),?_⟩
    have t := one_site (e:=2*n-1) (n:=2*n) (fun i hi he => ag i (by omega))
    split_ifs at t <;> omega
  · let z : Word := fun j => !(v (2*j+1))
    have good := propagate_left hv right
    have ag : ∀ i, 0 < i → i < 2*n → v i = mu z i := by
      intro i hlo hi
      by_cases he : i%2=0
      · have t : 2*(i/2)=i := by omega
        have h := opposite (Ne.symm (good (i/2) (by omega) (by omega)))
        simpa [mu,he,z,t] using h
      · have t : 2*(i/2)+1=i := by omega
        simp [mu,he,z,t]
    refine ⟨z,decode_free (lo:=1) hv (by decide) (fun i hl hi => ag i (by omega) (by omega)),?_⟩
    have t := one_site (e:=0) (n:=2*n) (fun i hi he => ag i (by omega) hi)
    split_ifs at t <;> omega

private theorem delicate_congr {w y : Word} {n k} (hw : Delicate w n k)
    (eq : Same y w n) : Delicate y n k := by
  intro v hv hd i hi
  rw [dist_congr eq] at hd
  exact (eq i hi).trans (hw v hv hd i hi)

private theorem zero_or_far {w v : Word} {n k} (h : Delicate w n k)
    (hv : Free v n) : dist w v n = 0 ∨ k < dist w v n := by
  by_cases s : dist w v n ≤ k
  · exact Or.inl ((same_zero ..).mpr (h v hv s))
  · exact Or.inr (by omega)

/-- Two delicate half-blocks force all damage into one half. -/
private theorem boost {w : Word} {n k : Nat} (hn : 4 ≤ n)
    (h : Delicate w n k) (half₀ : Same (mu w) w n)
    (half₁ : Same (shift (mu w) n) (bar w) n) : Delicate (mu w) (2*n) (2*k) := by
  intro v hv hd
  let a := dist (mu w) v n
  let b := dist (shift (mu w) n) (shift v n) n
  have sum : dist (mu w) v (2*n) = a+b := by
    simpa [two_mul,a,b] using dist_split (mu w) v n n
  have lfree : Free v n := fun s p hp lim => hv s p hp (by omega)
  have rfree : Free (shift v n) n := free_factor hv n n (by omega)
  have ha : a=0 ∨ k<a := zero_or_far (delicate_congr h half₀) lfree
  have hb : b=0 ∨ k<b := zero_or_far (delicate_congr (delicate_bar h) half₁) rfree
  have either : a=0 ∨ b=0 := by omega
  have seed : (Pair v 0 ∧ Pair v 1) ∨ (Pair v (n-1) ∧ Pair v (n-2)) := by
    rcases either with hs | hs
    · have eq := (same_zero ..).mp hs
      have good (j : Nat) (hj : 2*j+1 < n) : Pair v j := by
        have t := pair_mu w j
        unfold Pair at *
        rw [← eq _ (by omega),← eq _ hj]; exact t
      exact Or.inl ⟨good _ (by omega),good _ (by omega)⟩
    · have eq := (same_zero ..).mp hs
      have good (j : Nat) (h1 : n ≤ 2*j) (h2 : j<n) : Pair v j := by
        have f (i : Nat) (lo : n ≤ i) (hi : i<2*n) : mu w i = v i := by
          have t := eq (i-n) (by omega)
          simpa [shift,show n+(i-n)=i by omega] using t
        unfold Pair
        rw [← f _ h1 (by omega),← f _ (by omega) (by omega)]; exact pair_mu w j
      exact Or.inr ⟨good _ (by omega) (by omega),good _ (by omega) (by omega)⟩
  obtain ⟨z,hz,edge⟩ := decode hv hn seed
  have tri := dist_triangle (mu w) v (mu z) (2*n)
  rw [dist_mu] at tri
  have par := h z hz (by omega)
  have zz := (same_zero ..).mpr par
  -- Replace the parent by its equal block on this finite interval.
  have t : Same (mu z) (mu w) (2*n) := by
    intro i hi
    simp [mu,par (i/2) (by omega)]
  have ds : dist (mu z) v (2*n) = dist v (mu z) (2*n) := by
    have sym (u x : Word) (m : Nat) : dist u x m = dist x u m := by
      induction m with
      | zero => rfl
      | succ m ih => simp [dist,ih,eq_comm]
    exact sym .. 
  rw [dist_congr t] at ds
  apply (same_zero ..).mp
  omega

/-- The first 2^m entries are the finite Thue–Morse block. -/
def block : Nat → Word
  | 0 => fun _ => false
  | m+1 => mu (block m)

theorem block_free (m : Nat) : Free (block m) (2^m) := by
  induction m with
  | zero => intro s p hp hn; simp at hn; omega
  | succ m ih => simpa [block,pow_succ,Nat.mul_comm] using free_mu ih

private theorem halves (m : Nat) :
    Same (mu (block m)) (block m) (2^m) ∧
    Same (shift (mu (block m)) (2^m)) (bar (block m)) (2^m) := by
  induction m with
  | zero =>
    constructor <;> intro i hi <;> have h : i=0 := by simpa using hi
    all_goals subst i; decide
  | succ m ih =>
    let n := 2^m
    have e : 2^(m+1) = 2*n := by simp [n,pow_succ,Nat.mul_comm]
    rw [e]
    constructor
    · intro i hi
      have t := ih.1 (i/2) (by change i/2<n; omega)
      change mu (mu (block m)) i = mu (block m) i
      unfold mu at t ⊢
      split_ifs at * <;> simp_all
    · intro i hi
      have t := ih.2 (i/2) (by change i/2<n; omega)
      change mu (block m) (n+i/2) = !(block m (i/2)) at t
      change mu (mu (block m)) (2*n+i) = !(mu (block m) i)
      have a : (2*n+i)/2=n+i/2 := by omega
      have b : (2*n+i)%2=i%2 := by omega
      simp only [mu,a,b] at *
      split_ifs at * <;> simp_all

private def eight (a b c d e f g h : Bool) : Word
  | 0 => a | 1 => b | 2 => c | 3 => d
  | 4 => e | 5 => f | 6 => g | _ => h

private abbrev valid8 (a b c d e f g h : Bool) :=
  No3 a b c ∧ No3 b c d ∧ No3 c d e ∧ No3 d e f ∧ No3 e f g ∧ No3 f g h ∧
  No5 a b c d e ∧ No5 b c d e f ∧ No5 c d e f g ∧ No5 d e f g h ∧
  No7 a b c d e f g ∧ No7 b c d e f g h

private theorem base_table : ∀ a b c d e f g h : Bool,
    dist (block 3) (eight a b c d e f g h) 8 ≤ 1 → valid8 a b c d e f g h →
    dist (block 3) (eight a b c d e f g h) 8 = 0 := by
  intro a b c d e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide +kernel

private theorem base : Delicate (block 3) 8 1 := by
  intro v hv hd
  apply (same_zero ..).mp
  exact base_table (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) hd
    ⟨no3 (s:=0) hv (by decide),no3 (s:=1) hv (by decide),
     no3 (s:=2) hv (by decide),no3 (s:=3) hv (by decide),
     no3 (s:=4) hv (by decide),no3 (s:=5) hv (by decide),
     no5 (s:=0) hv (by decide),no5 (s:=1) hv (by decide),
     no5 (s:=2) hv (by decide),no5 (s:=3) hv (by decide),
     no7 (s:=0) hv (by decide),no7 (s:=1) hv (by decide)⟩

theorem block_isolation (j : Nat) :
    Delicate (block (j+3)) (2^(j+3)) (2^j) := by
  induction j with
  | zero => exact base
  | succ j ih =>
    have n4 : 4 ≤ 2^(j+3) := by
      have hj : 0 < 2^j := by positivity
      rw [pow_add]; norm_num; omega
    have res := boost n4 ih (halves (j+3)).1 (halves (j+3)).2
    simpa only [block, Nat.succ_add, pow_succ, Nat.mul_comm] using res

/-- The binary overlap-free branch of Question 21, with both words restricted
to their first n entries and dist counting the differing positions there. -/
theorem question21 : ∀ k : Nat, ∃ n : Nat, ∃ w : Word,
    0 < n ∧ Free w n ∧ ∀ v : Word, 0 < dist w v n → dist w v n ≤ k → ¬ Free v n := by
  intro k
  refine ⟨2^(k+3),block (k+3),by positivity,block_free _,?_⟩
  intro v hd hk hv
  have aux : ∀ m : Nat, m ≤ 2^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      have hpos : 0 < 2^m := by positivity
      omega
  have b := aux k
  have t := block_isolation k v hv (by omega)
  have z := (same_zero ..).mpr t
  omega

end FiniteDelicate

