import WangEight.PairHeights
import WangEight.OddShape

/-! The half-prefix walk with an ordered list of required occupied dominoes. -/
namespace WangEight.Physical
open WangEight.Endpoints

def level (x : ℤ) : ℤ := (x+1)/2
def near (v u : ℤ) : ℤ := min |v| |v-u|

/-- A skipped domino moves its half-level by at most one. At a selected
midpoint x the start and the two possible exits are prescribed. -/
inductive Walk : ℕ → ℤ → ℤ → List ℤ → Prop
  | nil (a : ℤ) : Walk 0 a a []
  | skip {m : ℕ} {a b h : ℤ} {xs : List ℤ} (step : |b-a| ≤ 1)
      (rest : Walk m b h xs) : Walk (m+1) a h xs
  | take {m : ℕ} {b h x : ℤ} {xs : List ℤ}
      (step : b=level x ∨ b=level x+direction x)
      (rest : Walk m b h xs) : Walk (m+1) (level x) h (x::xs)

private theorem dir_val (x : ℤ) : direction x = 1 ∨ direction x = -1 := by
  unfold direction; split <;> simp_all

private theorem short_step {x b : ℤ} (step : b=level x ∨ b=level x+direction x) :
    |b-level x|≤1 := by
  rcases dir_val x with h|h <;> rcases step with e|e <;> rw [abs_le] <;> omega

theorem Walk.sublist {m a h xs} (w : Walk m a h xs) {ys} (hs : ys.Sublist xs) : Walk m a h ys := by
  induction w generalizing ys with
  | nil a => cases hs; exact .nil a
  | skip step rest ih => exact Walk.skip step (ih hs)
  | take step rest ih =>
    cases hs with
    | cons _ hs => exact Walk.skip (short_step step) (ih hs)
    | cons_cons _ hs => exact Walk.take step (ih hs)

def first (h : ℤ) : List ℤ → ℤ
  | [] => h
  | x::_ => level x

def gaps (h : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => 1 + near (first h xs-level x) (direction x) + gaps h xs

def cost (a h : ℤ) (xs : List ℤ) : ℤ := |first h xs-a| + gaps h xs

theorem Walk.cost_le {m a h xs} (w : Walk m a h xs) : cost a h xs ≤ m := by
  induction w with
  | nil a => simp [cost,first,gaps]
  | @skip m a b h xs step rest ih =>
    have ht := abs_add_le (first h xs-b) (b-a)
    rw [show first h xs-b+(b-a)=first h xs-a by ring] at ht
    unfold cost at *
    omega
  | @take m b h x xs step rest ih =>
    unfold cost at *
    change |level x-level x|+(1+near (first h xs-level x) (direction x)+gaps h xs) ≤ (m+1:ℕ)
    rw [sub_self,abs_zero,zero_add]
    have hnear : near (first h xs-level x) (direction x) ≤ |first h xs-b| := by
      rcases step with rfl|rfl
      · exact min_le_left _ _
      · simp only [near,show first h xs-(level x+direction x) = first h xs-level x-direction x by ring]
        exact min_le_right _ _
    omega

/-- Choose, from every marked domino, one of the two undoubled prefix
endpoints. Their values are x and x+1, with order depending on parity. -/
inductive SingleChoices : List ℤ → List ℤ → Prop
  | nil : SingleChoices [] []
  | cons {x t : ℤ} {xs ts : List ℤ} (edge : t=x ∨ t=x+1)
      (tail : SingleChoices xs ts) : SingleChoices (x::xs) (t::ts)

def balance (h : ℤ) : List ℤ → ℤ
  | [] => -h
  | t::ts => -t - balance h ts

private theorem local_bound {x t b : ℤ} (step : b=level x ∨ b=level x+direction x)
    (edge : t=x ∨ t=x+1) : |level x+b-t|≤1 := by
  unfold level direction at *
  split at step <;> rw [abs_le] <;> rcases step with rfl|rfl <;> rcases edge with rfl|rfl <;> omega

theorem Walk.six_score_bound {m a h xs} (w : Walk m a h xs) {ts}
    (ch : SingleChoices xs ts) : |a+balance h ts|≤m := by
  induction w generalizing ts with
  | nil a => cases ch; simp [balance]
  | @skip m a b h xs step rest ih =>
    have hb := ih ch
    rw [abs_le] at step hb ⊢
    omega
  | @take m b h x xs step rest ih =>
    cases ch with
    | @cons _ t _ ts edge tail =>
      have he := local_bound step edge
      have hb := ih tail
      rw [abs_le] at he hb ⊢
      simp only [balance]
      omega

theorem Walk.six_offsets {m : ℕ} {h a b c d e f : ℤ}
    (w : Walk m 0 h [a,b,c,d,e,f]) :
    |(-a+b-c+d-e+f-h)|+3 ≤ m := by
  have low : SingleChoices [a,b,c,d,e,f] [a+1,b,c+1,d,e+1,f] :=
    .cons (.inr rfl) (.cons (.inl rfl) (.cons (.inr rfl) (.cons (.inl rfl) (.cons (.inr rfl) (.cons (.inl rfl) .nil)))))
  have high : SingleChoices [a,b,c,d,e,f] [a,b+1,c,d+1,e,f+1] :=
    .cons (.inl rfl) (.cons (.inr rfl) (.cons (.inl rfl) (.cons (.inr rfl) (.cons (.inl rfl) (.cons (.inr rfl) .nil)))))
  have hl := w.six_score_bound low
  have hh := w.six_score_bound high
  simp only [balance,zero_add,abs_le] at hl hh
  have : |(-a+b-c+d-e+f-h)| ≤ (m:ℤ)-3 := by rw [abs_le]; omega
  omega

end WangEight.Physical
