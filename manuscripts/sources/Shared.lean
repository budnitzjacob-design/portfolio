import NNIParsimony.Global

namespace SharedBlocks
open NNIParsimony Polynomial
noncomputable section

-- The coefficient for score s is zero when the exterior degree is negative.
def weight (ns : List ℕ) (d k s : ℕ) : ℝ :=
  if d+s ≤ k then ((forestPoly ns).coeff (k-(d+s)) : ℝ) else 0

private theorem weight_drop (ns : List ℕ) (d k s : ℕ) (hs : 1 ≤ s)
    (bound : 3*k ≤ ns.sum + 3*d + 5) (inside : d+s ≤ k) :
    weight ns d k (s+1) < weight ns d k s := by
  by_cases h : d+(s+1) ≤ k
  · let j := k-(d+(s+1))
    have size : 3*j+1 ≤ ns.sum := by dsimp [j]; omega
    have shift : k-(d+s) = j+1 := by dsimp [j]; omega
    simp [weight,inside,h,shift]
    exact_mod_cast forest_coeff_increasing ns j size
  · have heq : k-(d+s) = 0 := by omega
    simp [weight,h,inside,heq,forest_coeff_zero]

private theorem weight_falls (ns : List ℕ) (d k : ℕ)
    (bound : 3*k ≤ ns.sum + 3*d + 5) :
    Antitone (fun s => weight ns d k (max 1 s)) := by
  apply antitone_nat_of_succ_le
  intro s
  cases s with
  | zero => simp
  | succ s =>
    simp only [Nat.max_eq_right (by omega : 1 ≤ s+1),
      Nat.max_eq_right (by omega : 1 ≤ s+1+1)]
    by_cases h : d+(s+1) ≤ k
    · exact (weight_drop ns d k (s+1) (by omega) bound h).le
    · simp [weight,h,show ¬ d+(s+1+1) ≤ k by omega]

-- The index correspondence comes from transporting the same fixed leaf states.
structure Minor where
  t : BTree
  u : BTree
  leaves_eq : t.leaves = u.leaves
  labels : CharacterIndex t ≃ CharacterIndex u
  constants : ∀ i, characterScore t i = 0 → characterScore u (labels i) = 0

def minorGap (M : Minor) (ns : List ℕ) (d k : ℕ) : ℝ :=
  weightedGap (characterScore M.t) (fun i => characterScore M.u (M.labels i)) (weight ns d k)

private theorem minor_clip (M : Minor) (ns : List ℕ) (d k : ℕ) :
    minorGap M ns d k = weightedGap (characterScore M.t)
      (fun i => characterScore M.u (M.labels i)) (fun s => weight ns d k (max 1 s)) := by
  unfold minorGap weightedGap
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : characterScore M.t i = 0
  · simp [h,M.constants i h]
  · simp [Nat.max_eq_right (by omega : 1 ≤ characterScore M.t i)]

theorem minor_nonneg (M : Minor) (ns : List ℕ) (d k : ℕ)
    (bound : 3*k ≤ ns.sum+3*d+5) : 0 ≤ minorGap M ns d k := by
  rw [minor_clip]
  exact global_weighted_nonnegative M.t M.u M.leaves_eq M.labels _ (weight_falls ns d k bound)

def MissingSplit (M : Minor) : Prop := ∃ i, characterScore M.t i = 1 ∧
  1 < characterScore M.u (M.labels i)

private theorem unmasked_pos (M : Minor) (ns : List ℕ) (k : ℕ) (hk : 1 ≤ k)
    (bound : 3*k ≤ ns.sum+5) (witness : MissingSplit M) : 0 < minorGap M ns 0 k := by
  have hb : 3*k ≤ ns.sum + 3*0 + 5 := by omega
  refine lt_of_le_of_ne (minor_nonneg M ns 0 k hb) ?_
  intro eq
  rw [minor_clip] at eq
  have tie := (global_weighted_eq_zero_iff M.t M.u M.leaves_eq M.labels _
    (weight_falls ns 0 k hb)).mp eq.symm
  obtain ⟨i, hi, hu⟩ := witness
  have two := character_score_bound M.u (M.labels i)
  have size := M.leaves_eq
  have drop := weight_drop ns 0 k 1 (by omega) hb (by omega)
  have bad := (tie 1 (by omega) (by simpa using drop) i).mp (by omega)
  omega

variable {m : ℕ}

def paths (n : Fin m → ℕ) (D : Finset (Fin m)) : List ℕ :=
  List.ofFn (fun i => n i - (if i ∈ D then 3 else 2))

private theorem lengths (n : Fin m → ℕ) (D : Finset (Fin m)) :
    (paths n ∅).sum ≤ (paths n D).sum + D.card := by
  simp only [paths,List.sum_ofFn]
  calc
    _ ≤ ∑ i : Fin m, ((n i - (if i ∈ D then 3 else 2)) + (if i ∈ D then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Finset.notMem_empty,ite_false]
      by_cases h : i ∈ D
      · simp [h]; omega
      · simp [h]
    _ = _ := by simp [Finset.sum_add_distrib]

def eligible (n : Fin m → ℕ) : Finset (Fin m) := Finset.univ.filter (fun i => 2 ≤ n i)

def margin (n : Fin m → ℕ) (M : Finset (Fin m) → Minor) (k : ℕ) : ℝ :=
  ∑ D ∈ (eligible n).powerset, (2:ℝ)^D.card * minorGap (M D) (paths n D) D.card k

theorem strict_margin (n : Fin m → ℕ) (M : Finset (Fin m) → Minor) (k : ℕ)
    (hk : 1 ≤ k) (h : 3*k ≤ (paths n ∅).sum+5) (split : MissingSplit (M ∅)) :
    0 < margin n M k := by
  unfold margin
  apply Finset.sum_pos'
  · intro D _
    apply mul_nonneg (by positivity)
    apply minor_nonneg
    have := lengths n D
    omega
  · refine ⟨∅,by simp,?_⟩
    simpa using unmasked_pos (M ∅) (paths n ∅) k hk h split

-- Products of the profiles of the enumerated binary assignments on the shared blocks.
def rootProduct (B : Fin m → BTree) (D : Finset (Fin m)) : Poly :=
  ∏ i : Fin m, if i ∈ D then (profile (outcomes (B i))).both
                          else (profile (outcomes (B i))).zero

private theorem forest_product (ns : List ℕ) :
    forestPoly ns = (ns.map pathPoly).prod := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [forestPoly,ih]

private theorem product_eq (B : Fin m → BTree) (D : Finset (Fin m))
    (ok : D ⊆ eligible (fun i => (B i).leaves)) :
    rootProduct B D = C ((2:ℤ)^D.card) *
      (X^D.card * forestPoly (paths (fun i => (B i).leaves) D)) := by
  classical
  have one (i : Fin m) :
      (if i ∈ D then (profile (outcomes (B i))).both else (profile (outcomes (B i))).zero) =
      (if i ∈ D then (2*X : Poly) else 1) *
        pathPoly ((B i).leaves - (if i ∈ D then 3 else 2)) := by
    rw [tree_profile]
    by_cases h : i ∈ D
    · have big : 2 ≤ (B i).leaves := (Finset.mem_filter.mp (ok h)).2
      simp [h, fib_as_path _ (by omega : 0 < (B i).leaves-1),
        show (B i).leaves-1-2 = (B i).leaves-3 by omega]
    · simp [h,fib_as_path _ (leaves_positive _)]
  have hp : (∏ i : Fin m, (if i ∈ D then (2*X : Poly) else 1)) = (2*X)^D.card := by
    rw [← Finset.prod_filter]
    simp
  unfold rootProduct
  simp_rw [one]
  rw [Finset.prod_mul_distrib,hp,mul_pow,forest_product]
  simp [paths,List.map_ofFn,List.prod_ofFn,mul_assoc]

def scoreWeight (P : Poly) (k s : ℕ) : ℝ :=
  if s ≤ k then (P.coeff (k-s) : ℝ) else 0

private theorem factor_weight (B : Fin m → BTree) (D : Finset (Fin m))
    (ok : D ⊆ eligible (fun i => (B i).leaves)) (k s : ℕ) :
    scoreWeight (rootProduct B D) k s = (2:ℝ)^D.card *
      weight (paths (fun i => (B i).leaves) D) D.card k s := by
  rw [product_eq B D ok]
  unfold scoreWeight
  split_ifs with small
  · rw [coeff_C_mul,coeff_X_pow_mul']
    by_cases h : D.card+s ≤ k
    · have enough : D.card ≤ k-s := by omega
      have eq : k-s-D.card = k-(D.card+s) := by omega
      simp [enough,weight,h,eq]
    · have short : ¬ D.card ≤ k-s := by omega
      simp [short,weight,h]
  · have h : ¬ D.card+s ≤ k := by omega
    simp [weight,h]

def scoreMargin (B : Fin m → BTree) (M : Finset (Fin m) → Minor) (k : ℕ) : ℝ :=
  ∑ D ∈ (eligible (fun i => (B i).leaves)).powerset,
    weightedGap (characterScore (M D).t) (fun i => characterScore (M D).u ((M D).labels i))
      (scoreWeight (rootProduct B D) k)

theorem strict_score_layer (B : Fin m → BTree) (M : Finset (Fin m) → Minor) (k : ℕ)
    (hk : 1 ≤ k) (h : 3*k ≤ (paths (fun i => (B i).leaves) ∅).sum+5)
    (split : MissingSplit (M ∅)) : 0 < scoreMargin B M k := by
  have eq : scoreMargin B M k = margin (fun i => (B i).leaves) M k := by
    apply Finset.sum_congr rfl
    intro D hD
    have ok := Finset.mem_powerset.mp hD
    unfold minorGap weightedGap
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [factor_weight B D ok,mul_assoc]
  rw [eq]
  exact strict_margin _ M k hk h split

-- The existing sharp NNI family lies precisely one unit below the trimmed-size condition.
theorem boundary (j : ℕ) :
    let a := cherry
    let b := caterpillar (3*j+1)
    (paths (fun i : Fin 4 => (![a,a,a,b] i).leaves) ∅).sum = 3*j ∧
    (nniGap a a a b).coeff (j+2) < 0 := by
  dsimp only
  constructor
  · simp [paths,List.ofFn_succ,cherry,BTree.leaves,caterpillar_leaves]
  · exact sharp_family_negative j

#print axioms strict_score_layer
#print axioms boundary

end
end SharedBlocks
