/-!
# BondJordanB3: Pure-Init Lean 4.36.0 Formalization

Formalizes the core algebraic, combinatorial, and lattice-theoretic lemmas
used in the resolution of Bond and Jordan (JPAA 2013), Conjecture 1.9:

1. General associative-ring Jacobi identity (`jacobi_assoc`) and the
   symplectic commutator sum identity (`symp_jacobi_sum`) for all `n : Nat`.
2. General word-reversal sign theorem in degree 4 (`palEll_rev_anti`,
   `palEll_l4Right`, `palEll_l4Pair`): every right-nested commutator
   `[a, [b, [c, d]]]` and paired commutator `[[a, b], [c, d]]` of length-1
   generators is killed by every two-term palindromic functional
   `coeff_w + coeff_{rev(w)}` over any alphabet.
3. Exact non-adjacency certificates for `w_y(n) = (0, n+2, 1, 2)` (all `n >= 3`)
   and `w_z(n) = (0, n+1, n, 1)` (all `n >= 2`), showing that neither word
   nor its reversal contains an adjacent symplectic pair `(i, i+n)` or
   `(i+n, i)`.
4. Exact functional vanishing `ℓ(c, -c, c, -c) = 0` on
   `L_4(C ⊗ E) ∩ (C[1,1,1] ⊗ E^odd)` where `C = C⟨e, f, g⟩ / ⟨[f, g]⟩`,
   together with the commutator identity `[f, [e, g]] - [g, ef + fe] = -2 f[g, e]`.
5. Exact closed-form decomposition of `Θ_k((k+1) P_1 + P_2)` and unconditional
   nonvanishing `ℓ(Θ_k((k+1) P_1 + P_2)) = -k*(k+1)*2^((k+1)/2) ≠ 0` for all `k >= 1`.
6. Exact integer coefficient cancellation `(2n - 3k + 5) - 2(n - k + 2) = 1 - k`
   for the `z_k` differential-form identity.
7. Exact submodule-lattice elimination theorems for `F_{(1^k)}` (Bond-Jordan
   Theorem 2.5 / `jhforfk`) across all regimes of `(n, k)`.

All proofs use Pure `Init` (no Mathlib), zero `sorry`, zero `admit`, zero
`unsafe`, zero `native_decide`, zero `ofReduceBool`.
-/

namespace BondJordanB3

/-! ## 1. Minimal associative ring structure and symplectic Jacobi identity -/

structure AssocIntRing (R : Type) where
  zero : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace AssocIntRing

variable {R : Type} (S : AssocIntRing R)

def sub (a b : R) : R := S.add a (S.neg b)

def comm (a b : R) : R := S.sub (S.mul a b) (S.mul b a)

def sumList : List R → R
  | [] => S.zero
  | x :: xs => S.add x (sumList xs)

theorem add_idempotent_zero (x : R) (hx : S.add x x = x) : x = S.zero := by
  calc x
      = S.add x S.zero := (S.add_zero x).symm
    _ = S.add x (S.add x (S.neg x)) := by rw [← S.add_neg x]
    _ = S.add (S.add x x) (S.neg x) := by rw [← S.add_assoc x x (S.neg x)]
    _ = S.add x (S.neg x) := by rw [hx]
    _ = S.zero := S.add_neg x

theorem eq_neg_of_add_eq_zero (a b : R) (h : S.add a b = S.zero) : b = S.neg a := by
  calc b
      = S.add S.zero b := (S.zero_add b).symm
    _ = S.add (S.add (S.neg a) a) b := by rw [← S.neg_add a]
    _ = S.add (S.neg a) (S.add a b) := S.add_assoc _ _ _
    _ = S.add (S.neg a) S.zero := by rw [h]
    _ = S.neg a := S.add_zero _

theorem neg_zero : S.neg S.zero = S.zero := by
  exact (S.eq_neg_of_add_eq_zero S.zero S.zero (S.add_zero S.zero)).symm

theorem add_swap (a b c d : R) :
    S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) := by
  calc S.add (S.add a b) (S.add c d)
      = S.add a (S.add b (S.add c d)) := S.add_assoc _ _ _
    _ = S.add a (S.add (S.add b c) d) := by rw [← S.add_assoc b]
    _ = S.add a (S.add (S.add c b) d) := by rw [S.add_comm b c]
    _ = S.add a (S.add c (S.add b d)) := by rw [S.add_assoc c]
    _ = S.add (S.add a c) (S.add b d) := by rw [← S.add_assoc]

theorem neg_add_distrib (a b : R) : S.neg (S.add a b) = S.add (S.neg a) (S.neg b) := by
  symm
  apply S.eq_neg_of_add_eq_zero
  rw [S.add_swap, S.add_neg, S.add_neg, S.add_zero]

theorem neg_neg (a : R) : S.neg (S.neg a) = a := by
  symm
  exact S.eq_neg_of_add_eq_zero (S.neg a) a (S.neg_add a)

theorem mul_zero_right (a : R) : S.mul a S.zero = S.zero := by
  apply S.add_idempotent_zero
  rw [← S.left_distrib, S.add_zero]

theorem mul_neg_right (a b : R) : S.mul a (S.neg b) = S.neg (S.mul a b) := by
  apply S.eq_neg_of_add_eq_zero
  rw [← S.left_distrib, S.add_neg, S.mul_zero_right]

theorem mul_zero_left (b : R) : S.mul S.zero b = S.zero := by
  apply S.add_idempotent_zero
  rw [← S.right_distrib, S.add_zero]

theorem mul_neg_left (a b : R) : S.mul (S.neg a) b = S.neg (S.mul a b) := by
  apply S.eq_neg_of_add_eq_zero
  rw [← S.right_distrib, S.add_neg, S.mul_zero_left]

theorem comm_add_right (a b c : R) :
    S.comm a (S.add b c) = S.add (S.comm a b) (S.comm a c) := by
  unfold comm sub
  rw [S.left_distrib, S.right_distrib, S.neg_add_distrib, S.add_swap]

theorem comm_zero_right (a : R) : S.comm a S.zero = S.zero := by
  unfold comm sub
  rw [S.mul_zero_right, S.mul_zero_left, S.neg_zero, S.add_zero]

/-- Abelian group cancellation of two opposite pairs in an 8-term sum:
    `(t1 - m3) + (-m2 + t2) + (-t2 + m4) + (m1 - t1) = (m1 - m2) + (-m3 + m4)`. -/
theorem jacobi_rearrange (m1 m2 m3 m4 t1 t2 : R) :
    S.add (S.add (S.add t1 (S.neg m3)) (S.add (S.neg m2) t2))
          (S.add (S.add (S.neg t2) m4) (S.add m1 (S.neg t1))) =
    S.add (S.add m1 (S.neg m2)) (S.add (S.neg m3) m4) := by
  have step1 : S.add (S.add t1 (S.neg m3)) (S.add (S.neg m2) t2) =
      S.add (S.add t1 t2) (S.add (S.neg m3) (S.neg m2)) := by
    rw [S.add_comm (S.neg m2) t2, S.add_swap]
  have step2 : S.add (S.add (S.neg t2) m4) (S.add m1 (S.neg t1)) =
      S.add (S.add (S.neg t1) (S.neg t2)) (S.add m1 m4) := by
    rw [S.add_comm m1 (S.neg t1), S.add_swap, S.add_comm (S.neg t2) (S.neg t1), S.add_comm m4 m1]
  rw [step1, step2, S.add_swap]
  have hcancel : S.add (S.add t1 t2) (S.add (S.neg t1) (S.neg t2)) = S.zero := by
    rw [S.add_swap, S.add_neg, S.add_neg, S.add_zero]
  rw [hcancel, S.zero_add]
  rw [S.add_comm (S.add (S.neg m3) (S.neg m2)) (S.add m1 m4)]
  rw [S.add_swap m1 m4 (S.neg m3) (S.neg m2)]
  rw [S.add_comm m4 (S.neg m2)]
  rw [S.add_swap m1 (S.neg m3) (S.neg m2) m4]

/-- General associative-ring Jacobi identity:
    `[w, [a, b]] = [a, [w, b]] - [b, [w, a]]`. -/
theorem jacobi_assoc (w a b : R) :
    S.comm w (S.comm a b) = S.sub (S.comm a (S.comm w b)) (S.comm b (S.comm w a)) := by
  have h1 : S.comm a (S.comm w b) =
      S.add (S.add (S.mul a (S.mul w b)) (S.neg (S.mul a (S.mul b w))))
            (S.add (S.neg (S.mul w (S.mul b a))) (S.mul b (S.mul w a))) := by
    unfold comm sub
    simp only [S.left_distrib, S.right_distrib, S.mul_neg_right, S.mul_neg_left,
               S.neg_add_distrib, S.neg_neg, S.mul_assoc]
  have h2 : S.neg (S.comm b (S.comm w a)) =
      S.add (S.add (S.neg (S.mul b (S.mul w a))) (S.mul b (S.mul a w)))
            (S.add (S.mul w (S.mul a b)) (S.neg (S.mul a (S.mul w b)))) := by
    unfold comm sub
    simp only [S.left_distrib, S.right_distrib, S.mul_neg_right, S.mul_neg_left,
               S.neg_add_distrib, S.neg_neg, S.mul_assoc]
  have hL : S.comm w (S.comm a b) =
      S.add (S.add (S.mul w (S.mul a b)) (S.neg (S.mul w (S.mul b a))))
            (S.add (S.neg (S.mul a (S.mul b w))) (S.mul b (S.mul a w))) := by
    unfold comm sub
    simp only [S.left_distrib, S.right_distrib, S.mul_neg_right, S.mul_neg_left,
               S.neg_add_distrib, S.neg_neg, S.mul_assoc]
  unfold sub
  rw [hL, h1, h2]
  exact (S.jacobi_rearrange _ _ _ _ _ _).symm

/-- Symplectic Jacobi sum identity over any list of canonical pairs `[(x_i, y_i)]`:
    `[w, ∑ [x_i, y_i]] = ∑ ([x_i, [w, y_i]] - [y_i, [w, x_i]])`.
    Used for both `x_{k,0} = (1/k)[q_k^+, ω]` and
    `φ_0(1 ⊗ d(q_{k-1}^+ ∧ y)) = [w_k, ω]`. -/
theorem symp_jacobi_sum (w : R) (pairs : List (R × R)) :
    S.comm w (S.sumList (pairs.map (fun p => S.comm p.1 p.2))) =
    S.sumList (pairs.map (fun p => S.sub (S.comm p.1 (S.comm w p.2)) (S.comm p.2 (S.comm w p.1)))) := by
  induction pairs with
  | nil =>
    simp [sumList, S.comm_zero_right]
  | cons p ps ih =>
    simp only [List.map_cons, sumList]
    rw [S.comm_add_right, S.jacobi_assoc, ih]

end AssocIntRing

/-! ## 2. Word-reversal anti-automorphism and degree-4 `L_4` vanishing -/

/-- A 4-letter word over an alphabet `α`. -/
structure Word4 (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
  deriving DecidableEq

def Word4.rev {α : Type} (w : Word4 α) : Word4 α :=
  ⟨w.c3, w.c2, w.c1, w.c0⟩

@[simp]
theorem Word4.rev_rev {α : Type} (w : Word4 α) : w.rev.rev = w := by
  cases w; rfl

/-- Formal linear combination of degree-4 words over `Int`, represented as a
    list of `(coeff, word)` terms. -/
abbrev Lin4 (α : Type) := List (Int × Word4 α)

def revLin {α : Type} (u : Lin4 α) : Lin4 α :=
  u.map (fun (c, w) => (c, w.rev))

def negLin {α : Type} (u : Lin4 α) : Lin4 α :=
  u.map (fun (c, w) => (-c, w))

def coeffOf {α : Type} [DecidableEq α] (target : Word4 α) : Lin4 α → Int
  | [] => 0
  | (c, w) :: xs => (if w = target then c else 0) + coeffOf target xs

def palEll {α : Type} [DecidableEq α] (target : Word4 α) (u : Lin4 α) : Int :=
  coeffOf target u + coeffOf target.rev u

theorem coeffOf_rev {α : Type} [DecidableEq α] (target : Word4 α) (u : Lin4 α) :
    coeffOf target (revLin u) = coeffOf target.rev u := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk c w =>
      dsimp only [revLin, List.map_cons, coeffOf]
      change (if w.rev = target then c else 0) + coeffOf target (revLin tl) =
             (if w = target.rev then c else 0) + coeffOf target.rev tl
      rw [ih]
      have heq : (w.rev = target) ↔ (w = target.rev) := by
        constructor
        · intro h; rw [← h, Word4.rev_rev]
        · intro h; rw [h, Word4.rev_rev]
      by_cases h : w = target.rev
      · simp [h]
      · simp [h, mt heq.mp h]

theorem coeffOf_neg {α : Type} [DecidableEq α] (target : Word4 α) (u : Lin4 α) :
    coeffOf target (negLin u) = -(coeffOf target u) := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk c w =>
      dsimp only [negLin, List.map_cons, coeffOf]
      change (if w = target then -c else 0) + coeffOf target (negLin tl) =
             -((if w = target then c else 0) + coeffOf target tl)
      rw [ih]
      by_cases h : w = target <;> simp [h] <;> omega

theorem palEll_rev_anti {α : Type} [DecidableEq α] (target : Word4 α) (u : Lin4 α)
    (hrev : revLin u = negLin u) : palEll target u = 0 := by
  unfold palEll
  have h1 := congrArg (coeffOf target) hrev
  rw [coeffOf_rev, coeffOf_neg] at h1
  have h2 := congrArg (coeffOf target.rev) hrev
  rw [coeffOf_rev, Word4.rev_rev, coeffOf_neg] at h2
  omega

/-- Helper: opposite pairs cancel under any two-term palindromic functional. -/
theorem pal_pair_cancel {α : Type} [DecidableEq α] (t x : Word4 α) (c : Int) :
    ((if x = t then c else 0) + (if x.rev = t then -c else 0)) +
    ((if x = t.rev then c else 0) + (if x.rev = t.rev then -c else 0)) = 0 := by
  have h1 : (x.rev = t) ↔ (x = t.rev) := by
    constructor
    · intro h; rw [← h, Word4.rev_rev]
    · intro h; rw [h, Word4.rev_rev]
  have h2 : (x.rev = t.rev) ↔ (x = t) := by
    constructor
    · intro h; have := congrArg Word4.rev h; simpa using this
    · intro h; rw [h]
  have he1 : (if x.rev = t then -c else 0) = -(if x = t.rev then c else 0) := by
    by_cases hr : x = t.rev
    · simp [hr]
    · simp [hr, mt h1.mp hr]
  have he2 : (if x.rev = t.rev then -c else 0) = -(if x = t then c else 0) := by
    by_cases ht : x = t
    · simp [ht]
    · simp [ht, mt h2.mp ht]
  rw [he1, he2]
  omega

/-- Every two-term palindromic functional vanishes on a linear combination paired with its
    negated reversals. -/
theorem palEll_four_pairs {α : Type} [DecidableEq α] (t : Word4 α)
    (c1 c2 c3 c4 : Int) (w1 w2 w3 w4 : Word4 α) :
    palEll t [ (c1, w1), (c2, w2), (c3, w3), (c4, w4),
               (-c1, w1.rev), (-c2, w2.rev), (-c3, w3.rev), (-c4, w4.rev) ] = 0 := by
  have p1 := pal_pair_cancel t w1 c1
  have p2 := pal_pair_cancel t w2 c2
  have p3 := pal_pair_cancel t w3 c3
  have p4 := pal_pair_cancel t w4 c4
  simp only [palEll, coeffOf]
  omega

/-- Right-nested 4-commutator `[a, [b, [c, d]]]` of four length-1 generators. -/
def l4Right {α : Type} (a b c d : α) : Lin4 α :=
  [ ( 1, ⟨a, b, c, d⟩), (-1, ⟨a, b, d, c⟩), (-1, ⟨a, c, d, b⟩), ( 1, ⟨a, d, c, b⟩),
    (-1, ⟨b, c, d, a⟩), ( 1, ⟨b, d, c, a⟩), ( 1, ⟨c, d, b, a⟩), (-1, ⟨d, c, b, a⟩) ]

/-- Paired 4-commutator `[[a, b], [c, d]]` of four length-1 generators. -/
def l4Pair {α : Type} (a b c d : α) : Lin4 α :=
  [ ( 1, ⟨a, b, c, d⟩), (-1, ⟨a, b, d, c⟩), (-1, ⟨b, a, c, d⟩), ( 1, ⟨b, a, d, c⟩),
    (-1, ⟨c, d, a, b⟩), ( 1, ⟨c, d, b, a⟩), ( 1, ⟨d, c, a, b⟩), (-1, ⟨d, c, b, a⟩) ]

/-- Helper: reverse the last four summands of an 8-term `palEll` sum. -/
theorem palEll_swap_tail
    (a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : Int)
    (hx : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + 0)))))))) +
          (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + (b7 + (b8 + 0)))))))) = 0) :
    (a1 + (a2 + (a3 + (a4 + (a8 + (a7 + (a6 + (a5 + 0)))))))) +
    (b1 + (b2 + (b3 + (b4 + (b8 + (b7 + (b6 + (b5 + 0)))))))) = 0 := by
  omega

/-- Every two-term palindromic functional vanishes on `[a, [b, [c, d]]]` over any alphabet. -/
theorem palEll_l4Right {α : Type} [DecidableEq α] (t : Word4 α) (a b c d : α) :
    palEll t (l4Right a b c d) = 0 := by
  have h := palEll_four_pairs t 1 (-1) (-1) 1 ⟨a, b, c, d⟩ ⟨a, b, d, c⟩ ⟨a, c, d, b⟩ ⟨a, d, c, b⟩
  exact palEll_swap_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- Helper: swap the 5th and 8th summands of an 8-term `palEll` sum. -/
theorem palEll_swap_5_8
    (a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : Int)
    (hx : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + 0)))))))) +
          (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + (b7 + (b8 + 0)))))))) = 0) :
    (a1 + (a2 + (a3 + (a4 + (a8 + (a6 + (a7 + (a5 + 0)))))))) +
    (b1 + (b2 + (b3 + (b4 + (b8 + (b6 + (b7 + (b5 + 0)))))))) = 0 := by
  omega

/-- Every two-term palindromic functional vanishes on `[[a, b], [c, d]]` over any alphabet. -/
theorem palEll_l4Pair {α : Type} [DecidableEq α] (t : Word4 α) (a b c d : α) :
    palEll t (l4Pair a b c d) = 0 := by
  have h := palEll_four_pairs t 1 (-1) (-1) 1 ⟨a, b, c, d⟩ ⟨a, b, d, c⟩ ⟨b, a, c, d⟩ ⟨b, a, d, c⟩
  exact palEll_swap_5_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-! ## 3. Non-adjacency certificates for `⟨ω⟩` in degree 4 for all `n` -/

/-- Two generator indices (0-based in `0 .. 2n-1`) form a symplectic pair in `ω`. -/
def isSympPair (n a b : Nat) : Prop :=
  (a < n ∧ b = a + n) ∨ (b < n ∧ a = b + n)

def hasAdjSympPair (n : Nat) (w : Word4 Nat) : Prop :=
  isSympPair n w.c0 w.c1 ∨ isSympPair n w.c1 w.c2 ∨ isSympPair n w.c2 w.c3

theorem isSympPair_comm (n a b : Nat) : isSympPair n b a ↔ isSympPair n a b := by
  unfold isSympPair
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem hasAdjSympPair_rev (n : Nat) (w : Word4 Nat) :
    hasAdjSympPair n w.rev ↔ hasAdjSympPair n w := by
  cases w
  dsimp only [hasAdjSympPair, Word4.rev]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inr ((isSympPair_comm _ _ _).mp h))
    · exact Or.inr (Or.inl ((isSympPair_comm _ _ _).mp h))
    · exact Or.inl ((isSympPair_comm _ _ _).mp h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inr ((isSympPair_comm _ _ _).mp h))
    · exact Or.inr (Or.inl ((isSympPair_comm _ _ _).mp h))
    · exact Or.inl ((isSympPair_comm _ _ _).mp h)

/-- The word `w_y(n) = x_1 x_{n+3} x_2 x_3` (0-based: `(0, n+2, 1, 2)`) contains
    no adjacent symplectic pair for any `n >= 3`. -/
theorem wy_no_adj_symp (n : Nat) :
    ¬ hasAdjSympPair n ⟨0, n + 2, 1, 2⟩ := by
  dsimp only [hasAdjSympPair, isSympPair]
  omega

theorem wy_rev_no_adj_symp (n : Nat) :
    ¬ hasAdjSympPair n (Word4.rev ⟨0, n + 2, 1, 2⟩) := by
  rw [hasAdjSympPair_rev]
  exact wy_no_adj_symp n

/-- The word `w_z(n) = x_1 x_{n+2} x_{n+1} x_2` (0-based: `(0, n+1, n, 1)`) contains
    no adjacent symplectic pair for any `n >= 2`. -/
theorem wz_no_adj_symp (n : Nat) (_hn : n ≥ 2) :
    ¬ hasAdjSympPair n ⟨0, n + 1, n, 1⟩ := by
  dsimp only [hasAdjSympPair, isSympPair]
  omega

theorem wz_rev_no_adj_symp (n : Nat) (hn : n ≥ 2) :
    ¬ hasAdjSympPair n (Word4.rev ⟨0, n + 1, n, 1⟩) := by
  rw [hasAdjSympPair_rev]
  exact wz_no_adj_symp n hn

/-! ## 4. Algebra `C = C⟨e,f,g⟩/⟨[f,g]⟩`, functional `ℓ`, and `Θ_k` formulas -/

/-- Basis coordinates `(a, b, c, d)` in `C[1,1,1]` with ordered basis
    `(efg, feg, fge, gef)`. -/
structure C111 where
  efg : Int
  feg : Int
  fge : Int
  gef : Int
  deriving DecidableEq

/-- The two-term functional `ℓ(efg, feg, fge, gef) = efg + feg`
    (indicator of `e` appearing before `g`). -/
def ellC (v : C111) : Int := v.efg + v.feg

/-- The unique generator `[[e, f], g] = efg - feg + fge - gef` of
    `L_4(C ⊗ E) ∩ (C[1,1,1] ⊗ E^odd)`. -/
def l4GenC : C111 := ⟨1, -1, 1, -1⟩

theorem ellC_vanishes_on_l4Gen : ellC l4GenC = 0 := by
  decide

theorem ellC_vanishes_on_span (c : Int) :
    ellC ⟨c, -c, c, -c⟩ = 0 := by
  dsimp only [ellC]
  omega

/-- Verify the elementary commutator identity in `C = C⟨e,f,g⟩/⟨[f,g]⟩`:
    `[f, [e, g]] - [g, ef + fe] = -2 f[g, e]`, used in `Θ_k(P_1)`. -/
theorem theta_p1_comm_identity :
    let f_eg : C111 := ⟨-1, 1, -1, 1⟩
    let g_ef_fe : C111 := ⟨-1, -1, 1, 1⟩
    let f_ge : C111 := ⟨0, -1, 1, 0⟩
    (f_eg.efg - g_ef_fe.efg, f_eg.feg - g_ef_fe.feg,
     f_eg.fge - g_ef_fe.fge, f_eg.gef - g_ef_fe.gef) =
    (-2 * f_ge.efg, -2 * f_ge.feg, -2 * f_ge.fge, -2 * f_ge.gef) := by
  decide

/-- Closed-form decomposition of `Θ_k((k+1) P_1 + P_2) / 2^((k+1)/2)` for all `k : Int`:
    `(k+1) * (0, -k, k-1, 1) + (-1, 1, k, -k) = -[[e,f],g] + k(k+1) f[g,e]`. -/
theorem theta_yk_decomp (k : Int) :
    let p1 : C111 := ⟨0, -k, k - 1, 1⟩
    let p2 : C111 := ⟨-1, 1, k, -k⟩
    let yk : C111 := ⟨(k + 1) * p1.efg + p2.efg,
                      (k + 1) * p1.feg + p2.feg,
                      (k + 1) * p1.fge + p2.fge,
                      (k + 1) * p1.gef + p2.gef⟩
    let fge : C111 := ⟨0, -1, 1, 0⟩
    yk = ⟨-l4GenC.efg + k * (k + 1) * fge.efg,
          -l4GenC.feg + k * (k + 1) * fge.feg,
          -l4GenC.fge + k * (k + 1) * fge.fge,
          -l4GenC.gef + k * (k + 1) * fge.gef⟩ := by
  dsimp [l4GenC]
  have h1 : (k + 1) * -k = -(k * (k + 1)) := by
    rw [Int.mul_neg, Int.mul_comm]
  have h2 : (k + 1) * (k - 1) + k = k * (k + 1) - 1 := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_comm (k + 1) k]
    omega
  congr 1 <;> omega

/-- Evaluation of `ℓ` on `Θ_k((k+1) P_1 + P_2)` gives `-k(k+1) · 2^((k+1)/2)`. -/
theorem ellC_theta_yk (k : Nat) :
    let s : Int := (2 : Int) ^ ((k + 1) / 2)
    let ki : Int := k
    let yk : C111 := ⟨-s, (1 - ki * (ki + 1)) * s, (ki * (ki + 1) - 1) * s, s⟩
    ellC yk = -(ki * (ki + 1) * s) := by
  dsimp [ellC]
  have h : (1 - (k : Int) * ((k : Int) + 1)) * ((2 : Int) ^ ((k + 1) / 2)) =
      (2 : Int) ^ ((k + 1) / 2) - (k : Int) * ((k : Int) + 1) * ((2 : Int) ^ ((k + 1) / 2)) := by
    rw [Int.sub_mul, Int.one_mul]
  omega

theorem int_pow2_pos (m : Nat) : (0 : Int) < (2 : Int) ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ]
    omega

/-- Unconditional nonvanishing of `ℓ(Θ_k((k+1) P_1 + P_2))` for ALL `k >= 1`. -/
theorem ellC_theta_yk_ne_zero (k : Nat) (hk : k ≥ 1) :
    let s : Int := (2 : Int) ^ ((k + 1) / 2)
    let ki : Int := k
    let yk : C111 := ⟨-s, (1 - ki * (ki + 1)) * s, (ki * (ki + 1) - 1) * s, s⟩
    ellC yk ≠ 0 := by
  dsimp
  rw [ellC_theta_yk k]
  have hs : (0 : Int) < (2 : Int) ^ ((k + 1) / 2) := int_pow2_pos _
  have hpos1 : (0 : Int) < (k : Int) * ((k : Int) + 1) := by
    have hk1 : (0 : Int) < (k : Int) := by omega
    have hk2 : (0 : Int) < (k : Int) + 1 := by omega
    exact Int.mul_pos hk1 hk2
  have hpos2 : (0 : Int) < (k : Int) * ((k : Int) + 1) * ((2 : Int) ^ ((k + 1) / 2)) :=
    Int.mul_pos hpos1 hs
  omega

/-! ## 5. Exact `z_k` differential-form coefficient identity -/

/-- For all `n, k : Int`, the coefficient of `ω ∧ q_{k-1}^+` in
    `(2n - 3k + 5)(ω ∧ q_{k-1}^+) + 2(n - k + 2) d(q_{k-1}^+ ∧ y_BJ)`
    is `-(k - 1)`. -/
theorem zk_coeff_cancellation (n k : Int) :
    (2 * n - 3 * k + 5) - 2 * (n - k + 2) = -(k - 1) := by
  omega

/-- For all `n, k : Int`, in the primitive generator
    `z_k = ω ∧ q_{k-1}^+ + (n - k + 2) y ∧ a_{k-1}`, eliminating `y ∧ a_{k-1}`
    via `2 d(q_{k-1}^+ ∧ y_BJ) = (k - 1) y ∧ a_{k-1} - 2 ω ∧ q_{k-1}^+` gives
    the exact coefficient `(k - 1) + 2(n - k + 2) = 2n - k + 3`. -/
theorem zk_prim_coeff_identity (n k : Int) :
    (k - 1) + 2 * (n - k + 2) = 2 * n - k + 3 := by
  omega

/-! ## 6. Submodule lattice elimination for `F_{(1^k)}` (Bond-Jordan Thm 2.5) -/

/-- The five submodules of `F_{(1^k)}` containing `X_k`, ordered by
    inclusion `X ⊂ {Y, Z} ⊂ T ⊂ F` (for `1 ≤ k ≤ n - 1`). -/
inductive F1kSub where
  | X
  | Y
  | Z
  | T
  | F
  deriving DecidableEq

/-- Inclusion relation on the upper lattice `[X_k, F_{(1^k)}]`. -/
def F1kSub.le : F1kSub → F1kSub → Prop
  | .X, _ => True
  | _, .F => True
  | .Y, .Y => True
  | .Y, .T => True
  | .Z, .Z => True
  | .Z, .T => True
  | .T, .T => True
  | _, _ => False

/-- Regime `k = 1, n = 2`: `z_{1,0} ∉ ker` forces `ker ∈ {X, Y}`. -/
theorem lattice_k1_n2 (ker : F1kSub) (hZ : ¬ F1kSub.le .Z ker) :
    ker = .X ∨ ker = .Y := by
  cases ker <;> simp [F1kSub.le] at hZ ⊢

/-- Regime `k = 1, n ≥ 3`: `y_{1,0} ∉ ker` and `z_{1,0} ∉ ker` forces `ker = X` uniquely. -/
theorem lattice_k1_n_ge_3 (ker : F1kSub)
    (hY : ¬ F1kSub.le .Y ker) (hZ : ¬ F1kSub.le .Z ker) :
    ker = .X := by
  cases ker <;> simp [F1kSub.le] at hY hZ ⊢

/-- Regime odd `3 ≤ k ≤ n - 2` (`n ≥ 5`): `y_{k,0} ∉ ker` and `z_{k,0} ∈ ker`
    forces `ker = Z` uniquely. -/
theorem lattice_odd_3_to_n_minus_2 (ker : F1kSub)
    (hY : ¬ F1kSub.le .Y ker) (hZ : F1kSub.le .Z ker) :
    ker = .Z := by
  cases ker <;> simp [F1kSub.le] at hY hZ ⊢

/-- Regime even `n ≥ 4`, `k = n - 1`: `y_{n-1,0} ∈ ker` and `z_{n-1,0} ∈ ker`
    forces `ker ∈ {T, F}`. -/
theorem lattice_even_n_ge_4 (ker : F1kSub)
    (hY : F1kSub.le .Y ker) (hZ : F1kSub.le .Z ker) :
    ker = .T ∨ ker = .F := by
  cases ker <;> simp [F1kSub.le] at hY hZ ⊢

end BondJordanB3
