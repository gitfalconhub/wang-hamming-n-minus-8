import WangEight.Endpoints
import WangEight.EvenScoring

namespace WangEight.Endpoints

/-- Sum the values after adding all s ordered choices of independent signs. -/
def blur : ℕ → (ℤ → ℕ) → ℤ → ℕ
  | 0, f, z => f z
  | s+1, f, z => blur s f (z-1) + blur s f (z+1)

private theorem blur_add (s : ℕ) (f g : ℤ → ℕ) (z : ℤ) :
    blur s (fun t => f t + g t) z = blur s f z + blur s g z := by
  induction s generalizing z with
  | zero => rfl
  | succ s ih => simp only [blur,ih]; omega

theorem blur_translate (s : ℕ) (f : ℤ → ℕ) (z c : ℤ) :
    blur s (fun t => f (t+c)) z = blur s f (z+c) := by
  induction s generalizing z with
  | zero => rfl
  | succ s ih =>
    simp only [blur,ih]
    rw [show z-1+c=z+c-1 by ring, show z+1+c=z+c+1 by ring]

private theorem pair_convolution (s : ℕ) (f g : ℤ → ℕ) (z p x : ℤ) (hp : p=1 ∨ p= -1) :
    blur s (fun t =>
      f (t+p*(pair x).1) + f (t+p*(pair x).2) + g (t+p*(pair x).1-p*(pair x).2)) z =
      blur (s+1) f (z+p*(2*x+1)) + blur s g (z-2*p*direction x) := by
  rw [blur_add,blur_add]
  rw [show (fun t => g (t+p*(pair x).1-p*(pair x).2)) =
      (fun t => g (t+(p*(pair x).1-p*(pair x).2))) from by funext t; congr 1; ring]
  simp only [blur_translate,blur,pair]
  have hu : direction x = 1 ∨ direction x = -1 := by unfold direction; split <;> simp_all
  rcases hp with rfl | rfl <;> rcases hu with h | h <;> rw [h] <;> ring_nf

/-- Replace each paired single by its midpoint and an independent sign. Doubly
occupied groups contribute their fixed signed endpoint difference. -/
def grouped (stop : ℕ → ℤ → ℤ → ℕ) : List ℤ → ℕ → ℕ → ℤ → ℤ → ℕ
  | [], s,u,p,z => blur s (stop u p) z
  | x::xs,s,u,p,z =>
    grouped stop xs (s+1) (u+1) (-p) (z+p*(2*x+1)) +
    grouped stop xs s (u+2) p (z-2*p*direction x)

theorem grouped_eq_blur_exact (stop : ℕ → ℤ → ℤ → ℕ) (xs : List ℤ) (s u : ℕ)
    (p z : ℤ) (hp : p=1 ∨ p= -1) :
    grouped stop xs s u p z = blur s (exact stop xs u p) z := by
  induction xs generalizing u s p z with
  | nil => rfl
  | cons x xs ih =>
    rw [grouped, ih _ _ _ _ (by rcases hp with h|h <;> simp [h]), ih _ _ _ _ hp]
    exact (pair_convolution s (exact stop xs (u+1) (-p)) (exact stop xs (u+2) p) z p x hp).symm

theorem blur_zero (s : ℕ) (z : ℤ) : blur s (fun _ => 0) z = 0 := by
  induction s generalizing z with
  | zero => rfl
  | succ s ih => simp [blur,ih]

private theorem blur_even (b : Fin 3) (s : ℕ) (z : ℤ) :
    blur s (fun v => if |v| ≤ (2*(b.val : ℤ)) then 1 else 0) z =
      WangEight.Even.freeSigns b s z := by
  induction s generalizing z with
  | zero => simp [blur,WangEight.Even.freeSigns,abs_le]
  | succ s ih => simp [blur,WangEight.Even.freeSigns,ih]

private theorem grouped_even (b : Fin 3) (xs : List ℤ) (s u : ℕ) (z : ℤ)
    (hu : s%2=u%2) :
    grouped (scan (accept (2*b.val)) []) xs s u (WangEight.Even.phase s) z =
      WangEight.Even.raw b xs s u z := by
  induction xs generalizing s u z with
  | nil =>
    simp only [grouped, scan, accept, WangEight.Even.raw, Nat.cast_mul, Nat.cast_ofNat]
    by_cases good : s%2=0 ∧ u≤6
    · rcases good with ⟨hs,hc⟩
      simp only [hs, ←hu, hc, and_self, true_and, if_true, blur_even]
    · have h : ¬(u%2=0 ∧ u≤6) := by omega
      simp only [show ∀ z : ℤ, ¬(u%2=0 ∧ u≤6 ∧ |z| ≤ 2*(b.val:ℤ)) from fun _ h' => h ⟨h'.1,h'.2.1⟩,
        if_false, good, blur_zero]
  | cons x xs ih =>
    have ph : WangEight.Even.phase (s+1) = -WangEight.Even.phase s := by
      unfold WangEight.Even.phase; split <;> split <;> omega
    simp only [grouped,WangEight.Even.raw, ←ph]
    rw [ih _ _ _ (by omega),ih _ _ _ (by omega)]
    rfl

theorem even_exact (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    exact (scan (accept (2*b.val)) []) xs 0 (-1) (-2*h) = WangEight.Even.supportHits b h xs := by
  rw [WangEight.Even.supportHits_eq_raw, ← grouped_even b xs 0 0 _ rfl]
  exact (grouped_eq_blur_exact _ xs 0 0 (-1) (-2*h) (by decide)).symm

theorem even_scan (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    scan (accept (2*b.val)) (endpoints xs) 0 (-1) (-2*h) =
      (xs.sublists.map (WangEight.Even.supportHits b h)).sum := by
  have eq := scan_pairs_eq_supports (accept (2*b.val)) xs [] 0 (-1) (-2*h)
  simpa only [List.append_nil, even_exact] using eq

end WangEight.Endpoints
