import WangEight.EvenGroups

namespace WangEight.Even

def maxNat : List ℕ → ℕ
  | [] => 0
  | v::vs => max v (maxNat vs)

theorem member_le_max {v : ℕ} {l : List ℕ} (hv : v∈l) : v ≤ maxNat l := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rcases List.mem_cons.mp hv with e|hm
    · rw [e]; exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

def permitted : List ℤ := [-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7]

def envelope (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (parity : ℤ) : ℕ :=
  maxNat (permitted.map (fun a => if a%2=parity then value b j g u a else 0))

theorem sum_abs_bound (ds : List ℤ) (hu : ∀ d∈ds, d=1 ∨ d= -1) :
    -(ds.length:ℤ) ≤ ds.sum ∧ ds.sum ≤ ds.length := by
  induction ds with
  | nil => simp
  | cons v ds ih =>
    have hd := hu v (by simp)
    obtain ⟨hl,hr⟩ := ih (fun w hw => hu w (by simp [hw]))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons]
    omega

theorem value_le_envelope (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (a : ℤ)
    (hj : j≤5) (hu : ∀ i, u i=1 ∨ u i= -1) :
    value b j g u a ≤ envelope b j g u (a%2) := by
  by_cases ha : -7 ≤ a ∧ a ≤ 7
  · apply member_le_max
    apply List.mem_map.mpr
    refine ⟨a,?_,by simp⟩
    obtain ⟨hl,hr⟩ := ha
    interval_cases a <;> decide
  · simp only [value]
    split
    · rename_i h
      have s : g.singles.length ≤ 5 := by omega
      have l : j-g.singles.length≤3 := by omega
      unfold layer
      have eq : (((List.map (marked u) g.doubles).sublistsLen (j-g.singles.length)).map
        (fun ds => freeSigns b g.singles.length (2*(a+ds.sum)))).sum=0 := by
        apply List.sum_eq_zero
        intro term hterm
        obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp hterm
        obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hd
        have bd := sum_abs_bound ds (by
          intro d hds
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp (sub.subset hds)
          have z := hu p.1
          unfold marked
          split <;> omega)
        have hb := b.isLt
        apply freeSigns_vanish
        omega
      rw [eq]
      omega
    · omega

theorem alternating_mod_eq (l : List (Fin 7)) (x y : Shape) (eq : ∀ i, x i%2=y i%2) :
    alternating (l.map x)%2 = alternating (l.map y)%2 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,alternating]
    have e := eq i
    omega

theorem orient_mod_eq {x y : ℤ} (h : x%2=y%2) : orient x=orient y := by simp [orient,h]

def caps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (groups.map (fun g => envelope b j g (fun i => orient (x i)) ((alternating (g.singles.map x)-h)%2))).sum

theorem caps_congr (b : Fin 3) (h h' : ℤ) (x y : Shape) (j : ℕ)
    (eq : ∀ i, x i%2=y i%2) (eh : h%2 = h'%2) : caps b h x j = caps b h' y j := by
  unfold caps
  congr 1
  apply List.map_congr_left
  intro g _
  have ev := alternating_mod_eq g.singles x y eq
  have eu : (fun i => orient (x i)) = (fun i => orient (y i)) :=
    funext (fun i => orient_mod_eq (eq i))
  rw [eu, show (alternating (g.singles.map x)-h)%2 = (alternating (g.singles.map y)-h')%2 by omega]

theorem groupValues_le_caps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : j≤5) :
    groupValues b h x j ≤ caps b h x j := by
  apply List.sum_le_sum
  intro g _
  apply value_le_envelope _ _ _ _ _ hj
  intro i
  unfold orient
  split <;> simp

end WangEight.Even
