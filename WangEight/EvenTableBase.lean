import WangEight.EvenEnvelope
import Mathlib.Data.List.Perm.Basic

namespace WangEight.Even

@[simp] theorem layer_zero (b : Fin 3) (s : ℕ) (a : ℤ) (xs : List ℤ) :
    layer b s 0 a xs=freeSigns b s (2*a) := by simp [layer]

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

def canonical (p n : ℕ) : List ℤ := List.replicate p 1 ++ List.replicate n (-1)

theorem signs_perm (v : List ℤ) (h : ∀ x∈v, x=1 ∨ x= -1) :
    v.Perm (canonical (v.count 1) (v.count (-1))) := by
  apply (List.perm_replicate_append_replicate (by decide : (1:ℤ) ≠ -1)).mpr
  refine ⟨rfl,rfl,?_⟩
  intro a ha
  simpa using h a ha

theorem marked_unit (u : Shape) (hu : ∀ i, u i=1 ∨ u i= -1) (g : Group)
    (v : ℤ) (hv : v∈g.doubles.map (marked u)) : v=1 ∨ v= -1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  have := hu i.1
  unfold marked
  split <;> omega

/-- The cap depends only on group size, the counts of the two signs, and the
parity of the common singleton score. -/
def tableCap (b : Fin 3) (j s p n : ℕ) (par : ℤ) : ℕ :=
  if s≤j ∧ 2*j≤6+s then
    maxNat (permitted.map (fun a => if a%2=par then layer b s (j-s) a (canonical p n) else 0))
  else 0

theorem envelope_table (b : Fin 3) (j : ℕ) (g : Group) (u : Shape)
    (hu : ∀ i, u i=1 ∨ u i= -1) (par : ℤ) :
    envelope b j g u par =
    tableCap b j g.singles.length ((g.doubles.map (marked u)).count 1)
      ((g.doubles.map (marked u)).count (-1)) par := by
  unfold envelope tableCap
  split
  · rename_i hs
    congr 1
    apply List.map_congr_left
    intro a _
    split
    · simp only [value,if_pos hs]
      exact layer_perm b _ _ _ (signs_perm _ (marked_unit u hu g))
    · rfl
  · rename_i hn
    have e : ∀ a : ℤ, (if a%2=par then value b j g u a else 0)=0 := by
      intro a; simp [value,hn]
    simp [e,permitted,maxNat]

end WangEight.Even
