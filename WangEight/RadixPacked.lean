import WangEight.PackedSymmetry

namespace WangEight.FiniteCube
open WangEight.Words Finset

theorem packed_correct_radix {n k d : ℕ} (B : ℕ) (hb : 2^n+1<B) (y : Word n) :
    packedBall B (B^(n+1)) k d (state B (B^(n+1)) y).fresh = volume n k d y := by
  let J := B^(n+1)
  let s := (univ : Finset (Word n)).filter (fun x => jumps x ≤ k)
  let comp := (univ : Finset (Word n)).filter (fun x => ¬ jumps x ≤ k)
  let f (x : Word n) := J^(jumps x)*B^(hammingDist x y)
  have hn : (univ : Finset (Word n)).card = 2^n := by simp [Word]
  have hc : s.card ≤ 2^n := hn ▸ card_filter_le _ _
  have hp : 0 < B := by omega
  have hd (x : Word n) : hammingDist x y ≤ n := by simpa using (hammingDist_le_card_fintype (x:=x) (y:=y))
  have bound : (∑ x ∈ s, B^(hammingDist x y)) ≤ s.card * B^n := calc
    _ ≤ ∑ _x ∈ s, B^n := sum_le_sum (fun x _ => Nat.pow_le_pow_right hp (hd x))
    _ = _ := by simp
  have residue_small : (∑ x ∈ s, B^(hammingDist x y)) < J-1 := by
    have bc : s.card+1 < B := by omega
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
  rw [cumulative_correct _ _ _ _ (by omega)]
  unfold volume
  congr 1
  ext
  simp [s]


/-- Checking the low-change complementary count only uses the first seven
jump coefficients for each center, independently of the word length. -/
def lowTest (n B : ℕ) (s : State) : Bool :=
  let J := B^(n+1)
  let ref := (state B J (alternating n)).fresh
  (critical n).all fun d=>decide (packedBall B J 6 d ref ≤ packedBall B J 6 d s.fresh)

theorem of_low_radix {n d : ℕ} (hn : 8≤n) (hd : 2*d<n) (B : ℕ) (hb : 2^n+1<B)
    (check : explore B (B^(n+1)) (lowTest n B) n initial=true) (y : Word n) :
    volume n (n-8) d y ≤ volume n (n-8) d (ones n) := by
  by_cases small : 2*d≤n-8
  · exact volume_le_of_twice_radius_le small y
  by_cases half : n=2*d+1
  · exact (volume_eq_of_half hn half _ _).le
  have mem : d∈critical n := by simp [critical]; omega
  let J := B^(n+1)
  have hc := explore_path B J (lowTest n B) (List.ofFn (toggle y)).reverse initial (by simpa [J] using check)
  rw [List.foldl_reverse,state_list] at hc
  have ball := of_decide_eq_true (List.all_eq_true.mp hc d mem)
  change packedBall B J 6 d (state B J (alternating n)).fresh ≤ packedBall B J 6 d (state B J (toggle y)).fresh at ball
  rw [packed_correct_radix B hb,packed_correct_radix B hb] at ball
  have left := volume_add_transformed hn d y
  have right := volume_add_transformed hn d (ones n)
  have same := ball_eq d y (ones n)
  change volume n 6 d (toggle (ones n)) ≤ volume n 6 d (toggle y) at ball
  omega

theorem half_low_radix {n : ℕ} {B : ℕ}
    (ok : explore B (B^(n+2)) (lowTest (n+1) B) n (prepend B (B^(n+2)) 0 initial)=true) :
    explore B (B^(n+2)) (lowTest (n+1) B) (n+1) initial=true := by
  let J := B^(n+2)
  apply split_check _ _ _ _ _ ok
  have eq : prepend B J 1 initial = swap (prepend B J 0 initial) := by simp [prepend,swap,initial,Nat.add_comm]
  change explore B J (lowTest (n+1) B) n (prepend B J 1 initial)=true
  rw [eq,explore_swap _ _ _ (fun _=>rfl),ok]

end WangEight.FiniteCube
