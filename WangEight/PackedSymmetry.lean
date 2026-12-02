import WangEight.PackedCritical

namespace WangEight.FiniteCube

/-- Complementing the center exchanges the two possible preceding bits. -/
def swap (s : State) : State := ⟨s.afterOne,s.afterZero,s.fresh⟩

private theorem prepend_swap (B J : ℕ) (s : State) :
    prepend B J 0 (swap s) = swap (prepend B J 1 s) ∧
    prepend B J 1 (swap s) = swap (prepend B J 0 s) := by
  constructor <;> simp [prepend,swap,Nat.add_comm]

theorem explore_swap (B J : ℕ) (test : State→Bool) (symm : ∀ s, test (swap s)=test s)
    (n : ℕ) (s : State) : explore B J test n (swap s) = explore B J test n s := by
  induction n generalizing s with
  | zero => exact symm s
  | succ n ih =>
    simp only [explore,(prepend_swap B J s).1,(prepend_swap B J s).2,ih,Bool.and_comm]

theorem check_half (n : ℕ)
    (ok : explore (base (n+1)) ((base (n+1))^(n+2)) (critTest (n+1)) n
      (prepend (base (n+1)) ((base (n+1))^(n+2)) 0 initial) = true) :
    critCheck (n+1)=true := by
  let B := base (n+1)
  let J := B^(n+2)
  change explore B J (critTest (n+1)) n (prepend B J 0 initial) = true at ok
  apply split_check _ _ _ _ _ ok
  have eq : prepend B J 1 initial = swap (prepend B J 0 initial) := (prepend_swap B J initial).2
  change explore B J (critTest (n+1)) n (prepend B J 1 initial) = true
  rw [eq,explore_swap _ _ _ (fun _=>rfl),ok]

end WangEight.FiniteCube
