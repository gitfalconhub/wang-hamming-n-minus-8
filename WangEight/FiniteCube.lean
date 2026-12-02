import WangEight.WordsRadii

/-! Compute all Hamming ball volumes by a tensor product on the binary cube.
Leaves hold ordinary natural numbers. A power of the base records each Hamming
distance. The two moduli recover the cumulative count without digit carries. -/
namespace WangEight.FiniteCube
open WangEight.Words Finset

inductive Cube : ℕ → Type
  | leaf (value : ℕ) : Cube 0
  | node {n} (lo hi : Cube n) : Cube (n+1)

def read : {n : ℕ} → Cube n → Word n → ℕ
  | 0, .leaf v, _ => v
  | _+1, .node l r, y => read (if y 0 = 0 then l else r) (Fin.tail y)

def pair (f : ℕ → ℕ → ℕ) : {n : ℕ} → Cube n → Cube n → Cube n
  | 0, .leaf a, .leaf b => .leaf (f a b)
  | _+1, .node a b, .node c d => .node (pair f a c) (pair f b d)

theorem read_pair (f : ℕ → ℕ → ℕ) {n} (a c : Cube n) (y : Word n) :
    read (pair f a c) y = f (read a y) (read c y) := by
  induction a with
  | leaf => cases c; rfl
  | node a b ia ib => cases c; simp only [pair, read]; split <;> solve_by_elim

def transform (base : ℕ) : {n : ℕ} → Cube n → Cube n
  | 0, .leaf v => .leaf v
  | _+1, .node l r =>
    let a := transform base l
    let b := transform base r
    .node (pair (fun x y => x + base*y) a b) (pair (fun x y => base*x+y) a b)

theorem word_sum {n} (f : Word (n+1) → ℕ) :
    ∑ x, f x = (∑ x, f (Fin.cons 0 x)) + ∑ x, f (Fin.cons 1 x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)) f, Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

theorem dist_cons {n} (a : Fin 2) (x : Word n) (y : Word (n+1)) :
    hammingDist (Fin.cons a x) y = (if a = y 0 then 0 else 1) + hammingDist x (Fin.tail y) := by
  have hs {m} (u v : Word m) : hammingDist u v = ∑ i, if u i ≠ v i then 1 else 0 := by
    simp only [hammingDist, Finset.sum_boole, Nat.cast_id]
  rw [hs, Fin.sum_univ_succ, hs]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, ite_not]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem read_transform (B : ℕ) {n} (t : Cube n) (y : Word n) :
    read (transform B t) y = ∑ x, read t x * B ^ hammingDist x y := by
  induction t with
  | leaf v => simp [transform, read, hammingDist]
  | node a b ia ib =>
    rw [word_sum]
    simp only [transform, read, Fin.cons_zero, Fin.tail_cons, one_ne_zero, if_false, dist_cons, pow_add]
    generalize hy : y 0 = c
    fin_cases c <;> simp [read_pair, ia, ib, mul_left_comm, Finset.mul_sum]

private theorem bit_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> decide

def advance (prev bit : Fin 2) : ℕ := if prev = bit then 0 else 1

def extra : {n : ℕ} → Fin 2 → Word n → ℕ
  | 0, _, _ => 0
  | _+1, p, x => advance p (x 0) + extra (x 0) (Fin.tail x)

theorem jumps_cons {n} (a : Fin 2) (x : Word (n+1)) :
    jumps (Fin.cons a x) = advance a (x 0) + jumps x := by
  have j {m} (z : Word (m+1)) : jumps z = ∑ i : Fin m, if z i.castSucc ≠ z i.succ then 1 else 0 := by
    simp only [jumps, Finset.sum_boole, Nat.cast_id]
  rw [j, Fin.sum_univ_succ, j]
  simp only [advance, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, ite_not]

theorem extra_cons {n} (a : Fin 2) (x : Word n) : extra a x = jumps (Fin.cons a x) := by
  induction n generalizing a with
  | zero => simp [extra,jumps]
  | succ n ih =>
    rw [extra, ih, Fin.cons_self_tail, jumps_cons]

def seedFrom (k : ℕ) : (n : ℕ) → Fin 2 → ℕ → Cube n
  | 0, _, used => .leaf (if used ≤ k then 1 else 0)
  | n+1, p, used => .node (seedFrom k n 0 (used+advance p 0)) (seedFrom k n 1 (used+advance p 1))

theorem read_seedFrom (k n : ℕ) (p : Fin 2) (used : ℕ) (x : Word n) :
    read (seedFrom k n p used) x = if used + extra p x ≤ k then 1 else 0 := by
  induction n generalizing p used with
  | zero => simp [read, seedFrom, extra]
  | succ n ih =>
    simp only [seedFrom, read, extra]
    rcases bit_cases (x 0) with h|h <;> simp [h,ih,Nat.add_assoc]

def seed (k : ℕ) : (n : ℕ) → Cube n
  | 0 => .leaf 1
  | n+1 => .node (seedFrom k n 0 0) (seedFrom k n 1 0)

theorem read_seed {k n} (x : Word n) : read (seed k n) x = if jumps x ≤ k then 1 else 0 := by
  cases n with
  | zero => simp [seed,read,jumps]
  | succ n =>
    simp only [seed,read]
    have h := extra_cons (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at h
    rcases bit_cases (x 0) with hc|hc <;> rw [hc] at h <;> simp [hc,read_seedFrom,h]

end WangEight.FiniteCube
