import WangEight.FiniteCheck
/-! A two-state integer recurrence for the distance and change-count generating
function. The two states correspond to the bit immediately before the word. -/
namespace WangEight.FiniteCube
open WangEight.Words Finset

structure State where
  afterZero : ℕ
  afterOne : ℕ
  fresh : ℕ

def initial : State := ⟨1,1,1⟩

def prepend (B J : ℕ) (bit : Fin 2) (s : State) : State :=
  let a := if bit=0 then s.afterZero else B*s.afterZero
  let c := if bit=0 then B*s.afterOne else s.afterOne
  ⟨a+J*c,J*a+c,a+c⟩

def state (B J : ℕ) : {m : ℕ} → Word m → State
  | 0, _ => initial
  | _+1, y => prepend B J (y 0) (state B J (Fin.tail y))

def after (p : Fin 2) (s : State) := if p=0 then s.afterZero else s.afterOne

theorem state_after (B J : ℕ) {m} (y : Word m) (p : Fin 2) :
    after p (state B J y) = ∑ x : Word m, J^(extra p x)*B^(hammingDist x y) := by
  induction m generalizing p with
  | zero => simp [state,after,initial,extra,hammingDist]
  | succ n ih =>
    have h0 := ih (Fin.tail y) 0
    have h1 := ih (Fin.tail y) 1
    simp only [after,if_pos,one_ne_zero,if_false] at h0 h1
    rw [word_sum]
    simp only [state, prepend,after,extra,Fin.cons_zero,Fin.tail_cons,dist_cons,pow_add]
    have bit (b : Fin 2) : b=0 ∨ b=1 := by fin_cases b <;> decide
    rcases bit p with hp|hp <;> rcases bit (y 0) with hy|hy <;>
      simp [hp,hy,advance,h0,h1,Finset.mul_sum,mul_assoc,mul_left_comm]

theorem state_fresh (B J : ℕ) {m} (y : Word m) :
    (state B J y).fresh = ∑ x : Word m, J^(jumps x)*B^(hammingDist x y) := by
  cases m with
  | zero => simp [state,initial,jumps,hammingDist]
  | succ n =>
    have h0 := state_after B J (Fin.tail y) 0
    have h1 := state_after B J (Fin.tail y) 1
    simp only [after,if_pos,one_ne_zero,if_false] at h0 h1
    rw [word_sum]
    simp only [state,prepend,←extra_cons,dist_cons,pow_add]
    have bit (b : Fin 2) : b=0 ∨ b=1 := by fin_cases b <;> decide
    rcases bit (y 0) with hy|hy <;> simp [hy,h0,h1,Finset.mul_sum,mul_left_comm]

def packedBall (B J k d p : ℕ) := cumulative B d (p % J^(k+1) % (J-1))

theorem packed_correct {n k d : ℕ} (y : Word n) :
    packedBall (base n) ((base n)^(n+1)) k d (state (base n) ((base n)^(n+1)) y).fresh =
      volume n k d y := by
  let B := base n
  let J := B^(n+1)
  let s := (univ : Finset (Word n)).filter (fun x => jumps x ≤ k)
  let comp := (univ : Finset (Word n)).filter (fun x => ¬ jumps x ≤ k)
  let f (x : Word n) := J^(jumps x)*B^(hammingDist x y)
  have hn : (univ : Finset (Word n)).card = 2^n := by simp [Word]
  have hc : s.card ≤ 2^n := hn ▸ card_filter_le _ _
  have hp : 0 < B := by dsimp [B,base]; omega
  have hd (x : Word n) : hammingDist x y ≤ n := by simpa using (hammingDist_le_card_fintype (x:=x) (y:=y))
  have bound : (∑ x ∈ s, B^(hammingDist x y)) ≤ s.card * B^n := calc
    _ ≤ ∑ _x ∈ s, B^n := sum_le_sum (fun x _ => Nat.pow_le_pow_right hp (hd x))
    _ = _ := by simp
  have residue_small : (∑ x ∈ s, B^(hammingDist x y)) < J-1 := by
    have bc : s.card+1 < B := by dsimp [B,base]; omega
    have mult := Nat.mul_le_mul_right (B^n) (show s.card+2 ≤ B by omega)
    have bp := pow_pos hp n
    dsimp [J]
    rw [pow_succ, Nat.mul_comm (B^n) B]
    rw [Nat.add_mul] at mult
    omega
  have splitSum : (∑ x ∈ s, f x) + (∑ x ∈ comp, f x) = ∑ x, f x :=
    sum_filter_add_sum_filter_not _ (fun x => jumps x ≤ k) _
  have hJ : 0 < J := pow_pos hp _
  have cut : J^(k+1) ∣ ∑ x ∈ comp, f x := by
    apply dvd_sum
    intro x hx
    exact dvd_mul_of_dvd_left (pow_dvd_pow J (by have := (mem_filter.mp hx).2; omega)) _
  have low : (∑ x ∈ s, f x) < J^(k+1) := calc
    _ ≤ ∑ x ∈ s, J^k*B^(hammingDist x y) := by
      apply sum_le_sum
      intro x hx
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hJ (mem_filter.mp hx).2)
    _ = J^k*(∑ x ∈ s, B^(hammingDist x y)) := (Finset.mul_sum ..).symm
    _ < J^(k+1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hJ k)
  have jb : J ≡ 1 [MOD J-1] := by
    change J % (J-1) = 1 % (J-1)
    nth_rw 1 [show J=(J-1)+1 by omega]
    simp
  have residues : (∑ x ∈ s, f x) ≡ (∑ x ∈ s, B^(hammingDist x y)) [MOD J-1] := by
    apply Nat.ModEq.sum
    intro x _
    simpa [f] using (jb.pow (jumps x)).mul_right (B^hammingDist x y)
  change packedBall B J k d (state B J y).fresh = _
  rw [state_fresh]
  change cumulative B d (((∑ x, f x) % J^(k+1)) % (J-1)) = _
  rw [←splitSum, Nat.add_mod, Nat.mod_eq_zero_of_dvd cut, Nat.mod_eq_of_lt low, Nat.add_zero,
    Nat.mod_eq_of_lt low, show (∑ x ∈ s, f x) % (J-1) = (∑ x ∈ s, B^hammingDist x y) from
    Eq.trans residues (Nat.mod_eq_of_lt residue_small)]
  rw [cumulative_correct _ _ _ _ (by dsimp [B,base]; omega)]
  unfold volume
  congr 1
  ext
  simp [s]

end WangEight.FiniteCube
