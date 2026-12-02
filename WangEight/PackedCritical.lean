import WangEight.PackedCheck

namespace WangEight.FiniteCube
open WangEight.Words

def critical (n : ℕ) := [n/2-1,n/2-2,n/2-3]

def scoreLe (n p ref : ℕ) : Bool :=
  let B := base n
  let J := B^(n+1)
  let z := p % J^(n-8+1) % (J-1)
  let r := ref % J^(n-8+1) % (J-1)
  (critical n).all fun d => decide (cumulative B d z ≤ cumulative B d r)

def critTest (n : ℕ) (s : State) := scoreLe n s.fresh (state (base n) ((base n)^(n+1)) (ones n)).fresh

def critCheck (n : ℕ) := explore (base n) ((base n)^(n+1)) (critTest n) n initial

theorem of_critCheck {n d : ℕ} (hn : 8≤n) (hd : 2*d<n) (h : critCheck n=true) (y : Word n) :
    volume n (n-8) d y ≤ volume n (n-8) d (ones n) := by
  by_cases small : 2*d ≤ n-8
  · exact volume_le_of_twice_radius_le small y
  by_cases half : n = 2*d+1
  · exact (volume_eq_of_half hn half _ _).le
  have mem : d ∈ critical n := by simp [critical]; omega
  let B := base n
  let J := B^(n+1)
  have hc := explore_path B J (critTest n) (List.ofFn y).reverse initial (by simpa [critCheck,B,J] using h)
  rw [List.foldl_reverse,state_list] at hc
  have hh := List.all_eq_true.mp hc d mem
  change decide (packedBall B J (n-8) d (state B J y).fresh ≤ packedBall B J (n-8) d (state B J (ones n)).fresh) = true at hh
  simpa only [decide_eq_true_eq,B,J,packed_correct] using hh

/-- A checkpoint for a subtree. Proving each child separately bounds the
working memory of the kernel while still covering all words. -/
theorem split_check (B J : ℕ) (test : State → Bool) (r : ℕ) (s : State)
    (lo : explore B J test r (prepend B J 0 s) = true)
    (hi : explore B J test r (prepend B J 1 s) = true) :
    explore B J test (r+1) s = true :=
  Bool.and_eq_true_iff.mpr ⟨lo,hi⟩

end WangEight.FiniteCube
