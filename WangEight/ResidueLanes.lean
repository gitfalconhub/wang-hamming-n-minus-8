import Mathlib.Tactic.Ring

/-! A packed array of base-65536 digits, used only for replaying finite sums. -/
namespace WangEight.ResidueLanes

def base : ℕ := 65536

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * pack n (fun i => f (i+1))

def lane (i p : ℕ) := (p >>> (16*i)) % base

theorem lane_zero (p : ℕ) : lane 0 p=p%base := by simp [lane]

theorem lane_succ (i p : ℕ) : lane (i+1) p=lane i (p/base) := by
  simp only [lane,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ,pow_add,mul_comm (2^(16*i))]
  rfl

theorem lane_pack {n : ℕ} (f : ℕ→ℕ) (fit : ∀ i<n, f i<base) {i} (hi : i<n) :
    lane i (pack n f)=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have small := fit 0 (by omega)
    cases i with
    | zero => simp [lane_zero,pack,Nat.mod_eq_of_lt small]
    | succ i =>
      rw [lane_succ,pack,Nat.add_mul_div_left _ _ (by decide : 0<base),Nat.div_eq_of_lt small,zero_add]
      exact ih (fun i=>f (i+1)) (by intro k hk; exact fit (k+1) (by omega)) (by omega)

theorem pack_add (n : ℕ) (f g : ℕ→ℕ) :
    pack n (fun i => f i+g i)=pack n f+pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack]; rw [ih]; ring

theorem pack_mul (n a : ℕ) (f : ℕ→ℕ) :
    pack n (fun i=>a*f i)=a*pack n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack]; rw [ih]; ring

theorem pack_zero (n : ℕ) : pack n (fun _=>0)=0 := by
  induction n <;> simp_all [pack]

theorem pack_sum {α : Type} (n : ℕ) (xs : List α) (f : α → ℕ → ℕ) :
    pack n (fun i=>(xs.map (fun x=>f x i)).sum)=(xs.map (fun x=>pack n (f x))).sum := by
  induction xs with
  | nil => simp [pack_zero]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons]; rw [pack_add,ih]

def bitDigit (v : Bool) : ℕ := v.toNat

theorem pack_switch (n : ℕ) (bit : ℕ→Bool) (a b : ℕ) :
    pack n (fun i=>if bit i then b else a) =
      a*(pack n (fun _=>1)-pack n (fun i=>bitDigit (bit i)))+b*pack n (fun i=>bitDigit (bit i)) := by
  let lo := fun i=>bitDigit (!(bit i))
  let hi := fun i=>bitDigit (bit i)
  have both : (fun _ : ℕ=>1) = (fun i=>lo i+hi i) := by
    funext i; cases e : bit i <;> simp [lo,hi,e,bitDigit]
  have eq : (fun i=>if bit i then b else a) = (fun i=>a*lo i+b*hi i) := by
    funext i; cases e : bit i <;> simp [lo,hi,e,bitDigit]
  rw [eq,both,pack_add,pack_add,pack_mul,pack_mul]
  change _ = a*((pack n lo+pack n hi)-pack n hi)+b*pack n hi
  rw [Nat.add_sub_cancel]

end WangEight.ResidueLanes
