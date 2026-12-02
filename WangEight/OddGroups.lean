import WangEight.OddLarge
import WangEight.EvenEnvelope

/-! Grouping all double placements after choosing the singly used positions. -/
namespace WangEight.Odd

abbrev Group := WangEight.Even.Group

def groups : List Group := WangEight.Even.groups ++ [
  ⟨[0],[(1,false),(2,false),(3,false),(4,false),(5,false),(6,false)]⟩,
  ⟨[1],[(0,true),(2,false),(3,false),(4,false),(5,false),(6,false)]⟩,
  ⟨[2],[(0,true),(1,true),(3,false),(4,false),(5,false),(6,false)]⟩,
  ⟨[3],[(0,true),(1,true),(2,true),(4,false),(5,false),(6,false)]⟩,
  ⟨[4],[(0,true),(1,true),(2,true),(3,true),(5,false),(6,false)]⟩,
  ⟨[5],[(0,true),(1,true),(2,true),(3,true),(4,true),(6,false)]⟩,
  ⟨[6],[(0,true),(1,true),(2,true),(3,true),(4,true),(5,true)]⟩,
  ⟨[0,1,2],[(3,false),(4,false),(5,false),(6,false)]⟩,
  ⟨[0,1,3],[(2,true),(4,false),(5,false),(6,false)]⟩,
  ⟨[0,1,4],[(2,true),(3,true),(5,false),(6,false)]⟩,
  ⟨[0,1,5],[(2,true),(3,true),(4,true),(6,false)]⟩,
  ⟨[0,1,6],[(2,true),(3,true),(4,true),(5,true)]⟩,
  ⟨[0,2,3],[(1,false),(4,false),(5,false),(6,false)]⟩,
  ⟨[0,2,4],[(1,false),(3,true),(5,false),(6,false)]⟩,
  ⟨[0,2,5],[(1,false),(3,true),(4,true),(6,false)]⟩,
  ⟨[0,2,6],[(1,false),(3,true),(4,true),(5,true)]⟩,
  ⟨[0,3,4],[(1,false),(2,false),(5,false),(6,false)]⟩,
  ⟨[0,3,5],[(1,false),(2,false),(4,true),(6,false)]⟩,
  ⟨[0,3,6],[(1,false),(2,false),(4,true),(5,true)]⟩,
  ⟨[0,4,5],[(1,false),(2,false),(3,false),(6,false)]⟩,
  ⟨[0,4,6],[(1,false),(2,false),(3,false),(5,true)]⟩,
  ⟨[0,5,6],[(1,false),(2,false),(3,false),(4,false)]⟩,
  ⟨[1,2,3],[(0,true),(4,false),(5,false),(6,false)]⟩,
  ⟨[1,2,4],[(0,true),(3,true),(5,false),(6,false)]⟩,
  ⟨[1,2,5],[(0,true),(3,true),(4,true),(6,false)]⟩,
  ⟨[1,2,6],[(0,true),(3,true),(4,true),(5,true)]⟩,
  ⟨[1,3,4],[(0,true),(2,false),(5,false),(6,false)]⟩,
  ⟨[1,3,5],[(0,true),(2,false),(4,true),(6,false)]⟩,
  ⟨[1,3,6],[(0,true),(2,false),(4,true),(5,true)]⟩,
  ⟨[1,4,5],[(0,true),(2,false),(3,false),(6,false)]⟩,
  ⟨[1,4,6],[(0,true),(2,false),(3,false),(5,true)]⟩,
  ⟨[1,5,6],[(0,true),(2,false),(3,false),(4,false)]⟩,
  ⟨[2,3,4],[(0,true),(1,true),(5,false),(6,false)]⟩,
  ⟨[2,3,5],[(0,true),(1,true),(4,true),(6,false)]⟩,
  ⟨[2,3,6],[(0,true),(1,true),(4,true),(5,true)]⟩,
  ⟨[2,4,5],[(0,true),(1,true),(3,false),(6,false)]⟩,
  ⟨[2,4,6],[(0,true),(1,true),(3,false),(5,true)]⟩,
  ⟨[2,5,6],[(0,true),(1,true),(3,false),(4,false)]⟩,
  ⟨[3,4,5],[(0,true),(1,true),(2,true),(6,false)]⟩,
  ⟨[3,4,6],[(0,true),(1,true),(2,true),(5,true)]⟩,
  ⟨[3,5,6],[(0,true),(1,true),(2,true),(4,false)]⟩,
  ⟨[4,5,6],[(0,true),(1,true),(2,true),(3,true)]⟩,
  ⟨[0,1,2,3,4],[(5,false),(6,false)]⟩,
  ⟨[0,1,2,3,5],[(4,true),(6,false)]⟩,
  ⟨[0,1,2,3,6],[(4,true),(5,true)]⟩,
  ⟨[0,1,2,4,5],[(3,false),(6,false)]⟩,
  ⟨[0,1,2,4,6],[(3,false),(5,true)]⟩,
  ⟨[0,1,2,5,6],[(3,false),(4,false)]⟩,
  ⟨[0,1,3,4,5],[(2,true),(6,false)]⟩,
  ⟨[0,1,3,4,6],[(2,true),(5,true)]⟩,
  ⟨[0,1,3,5,6],[(2,true),(4,false)]⟩,
  ⟨[0,1,4,5,6],[(2,true),(3,true)]⟩,
  ⟨[0,2,3,4,5],[(1,false),(6,false)]⟩,
  ⟨[0,2,3,4,6],[(1,false),(5,true)]⟩,
  ⟨[0,2,3,5,6],[(1,false),(4,false)]⟩,
  ⟨[0,2,4,5,6],[(1,false),(3,true)]⟩,
  ⟨[0,3,4,5,6],[(1,false),(2,false)]⟩,
  ⟨[1,2,3,4,5],[(0,true),(6,false)]⟩,
  ⟨[1,2,3,4,6],[(0,true),(5,true)]⟩,
  ⟨[1,2,3,5,6],[(0,true),(4,false)]⟩,
  ⟨[1,2,4,5,6],[(0,true),(3,true)]⟩,
  ⟨[1,3,4,5,6],[(0,true),(2,false)]⟩,
  ⟨[2,3,4,5,6],[(0,true),(1,true)]⟩]

def halfOffset (s : ℕ) (h a : ℤ) : ℤ := a + if s%2=0 then -h else h-1

def layer (b : Fin 3) (s l : ℕ) (a : ℤ) (signs : List ℤ) : ℕ :=
  ((signs.sublistsLen l).map (fun ds => hit (2*b.val+1) s (2*(a+ds.sum) - if s%2=0 then 1 else 0))).sum

def groupValue (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (a : ℤ) : ℕ :=
  let s := g.singles.length
  if s≤j ∧ 2*j+s%2≤6+s then layer b s (j-s) a (g.doubles.map (WangEight.Even.marked u)) else 0

def groupValues (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (groups.map (fun g => groupValue b j g (fun i=>direction (x i))
    (halfOffset g.singles.length h (WangEight.Even.alternating (g.singles.map x))))).sum

def mass (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (((shapeList x).sublistsLen j).map (supportHits b h)).sum

def permitted : List ℤ := [-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10]

def envelope (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (parity : ℤ) : ℕ :=
  WangEight.Even.maxNat (permitted.map (fun a => if a%2=parity then groupValue b j g u a else 0))

theorem groupValue_le_envelope (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (a : ℤ)
    (hj : j≤5) (hu : ∀ i, u i=1 ∨ u i= -1) :
    groupValue b j g u a ≤ envelope b j g u (a%2) := by
  by_cases ha : -10 ≤ a ∧ a ≤ 10
  · apply WangEight.Even.member_le_max
    apply List.mem_map.mpr
    refine ⟨a,?_,by simp⟩
    obtain ⟨hl,hr⟩ := ha
    interval_cases a <;> decide
  · simp only [groupValue]
    split
    · rename_i h
      have s : g.singles.length ≤ 5 := by omega
      have l : j-g.singles.length≤3 := by omega
      unfold layer
      have eq : (((List.map (WangEight.Even.marked u) g.doubles).sublistsLen (j-g.singles.length)).map
        (fun ds => hit (2*b.val+1) g.singles.length (2*(a+ds.sum) - if g.singles.length%2=0 then 1 else 0))).sum=0 := by
        apply List.sum_eq_zero
        intro term hterm
        obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp hterm
        obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hd
        have bd := WangEight.Even.sum_abs_bound ds (by
          intro d hds
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp (sub.subset hds)
          have z := hu p.1
          unfold WangEight.Even.marked
          split <;> omega)
        have hb := b.isLt
        apply hit_zero_of_far
        split <;> omega
      rw [eq]
      omega
    · omega

def caps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (groups.map (fun g => envelope b j g (fun i => direction (x i))
    ((halfOffset g.singles.length h (WangEight.Even.alternating (g.singles.map x)))%2))).sum

theorem groupValues_le_caps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : j≤5) :
    groupValues b h x j ≤ caps b h x j := by
  apply List.sum_le_sum
  intro g _
  apply groupValue_le_envelope _ _ _ _ _ hj
  intro i
  unfold direction
  split <;> simp

theorem caps_congr (b : Fin 3) (h h' : ℤ) (x y : Shape) (j : ℕ)
    (eq : ∀ i, x i%2=y i%2) (eh : h%2=h'%2) : caps b h x j=caps b h' y j := by
  unfold caps
  congr 1
  apply List.map_congr_left
  intro g _
  have ev := WangEight.Even.alternating_mod_eq g.singles x y eq
  have eu : (fun i => direction (x i)) = (fun i => direction (y i)) := by
    funext i; simp [direction,eq i]
  rw [eu]
  unfold halfOffset
  split <;> congr 1 <;> omega

end WangEight.Odd
