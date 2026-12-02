import WangEight.OddGroups
import WangEight.EvenTableBase
import Mathlib.Data.List.Perm.Basic

namespace WangEight.Odd

@[simp] theorem layer_zero (b : Fin 3) (s : ℕ) (a : ℤ) (xs : List ℤ) :
    layer b s 0 a xs=hit (2*b.val+1) s (2*a-if s%2=0 then 1 else 0) := by simp [layer]

theorem layer_step (b : Fin 3) (s l : ℕ) (a x : ℤ) (xs : List ℤ) :
    layer b s (l+1) a (x::xs) =
    layer b s (l+1) a xs + layer b s l (a+x) xs := by
  simp [layer,List.sublistsLen_succ_cons,List.map_map,Function.comp_def,add_assoc]

theorem layer_perm (b : Fin 3) (s l : ℕ) (a : ℤ) {xs ys : List ℤ} (hp : xs.Perm ys) :
    layer b s l a xs=layer b s l a ys := by
  induction hp generalizing l a with
  | nil => rfl
  | cons x hp ih => cases l with
    | zero => simp
    | succ l => simp only [layer_step,ih]
  | swap x y xs =>
    cases l with
    | zero => simp
    | succ l =>
      cases l with
      | zero => simp [layer_step]; omega
      | succ l =>
        simp only [layer_step]
        rw [show a+x+y=a+y+x by ring]
        omega
  | trans p q ih jh => exact (ih _ _).trans (jh _ _)

/-- The cap depends only on group size, the counts of the two signs, and the
parity of the common singleton score. -/
def tableCap (b : Fin 3) (j s p n : ℕ) (par : ℤ) : ℕ :=
  if s≤j ∧ 2*j+s%2≤6+s then
    WangEight.Even.maxNat (permitted.map (fun a => if a%2=par then layer b s (j-s) a (WangEight.Even.canonical p n) else 0))
  else 0

theorem envelope_table (b : Fin 3) (j : ℕ) (g : Group) (u : Shape)
    (hu : ∀ i, u i=1 ∨ u i= -1) (par : ℤ) :
    envelope b j g u par =
    tableCap b j g.singles.length ((g.doubles.map (WangEight.Even.marked u)).count 1)
      ((g.doubles.map (WangEight.Even.marked u)).count (-1)) par := by
  unfold envelope tableCap
  split
  · rename_i hs
    congr 1
    apply List.map_congr_left
    intro a _
    split
    · simp only [groupValue,if_pos hs]
      exact layer_perm b _ _ _ (WangEight.Even.signs_perm _ (WangEight.Even.marked_unit u hu g))
    · rfl
  · rename_i hn
    have e : ∀ a : ℤ, (if a%2=par then groupValue b j g u a else 0)=0 := by
      intro a; simp [groupValue,hn]
    simp [e,permitted,WangEight.Even.maxNat]

end WangEight.Odd
