import WangEight.EvenFive

namespace WangEight.Even

/-- One choice of singleton positions. The remaining eligible doubles are
annotated by the sign contributed after counting earlier single positions. -/
structure Group where
  singles : List (Fin 7)
  doubles : List (Fin 7 × Bool)
  deriving DecidableEq

def groups : List Group := [
  ⟨[],[(0,true),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true)]⟩,
  ⟨[0,1],[(2,true),(3,true),(4,true),(5,true),(6,true)]⟩,
  ⟨[0,2],[(1,false),(3,true),(4,true),(5,true),(6,true)]⟩,
  ⟨[0,3],[(1,false),(2,false),(4,true),(5,true),(6,true)]⟩,
  ⟨[0,4],[(1,false),(2,false),(3,false),(5,true),(6,true)]⟩,
  ⟨[0,5],[(1,false),(2,false),(3,false),(4,false),(6,true)]⟩,
  ⟨[0,6],[(1,false),(2,false),(3,false),(4,false),(5,false)]⟩,
  ⟨[1,2],[(0,true),(3,true),(4,true),(5,true),(6,true)]⟩,
  ⟨[1,3],[(0,true),(2,false),(4,true),(5,true),(6,true)]⟩,
  ⟨[1,4],[(0,true),(2,false),(3,false),(5,true),(6,true)]⟩,
  ⟨[1,5],[(0,true),(2,false),(3,false),(4,false),(6,true)]⟩,
  ⟨[1,6],[(0,true),(2,false),(3,false),(4,false),(5,false)]⟩,
  ⟨[2,3],[(0,true),(1,true),(4,true),(5,true),(6,true)]⟩,
  ⟨[2,4],[(0,true),(1,true),(3,false),(5,true),(6,true)]⟩,
  ⟨[2,5],[(0,true),(1,true),(3,false),(4,false),(6,true)]⟩,
  ⟨[2,6],[(0,true),(1,true),(3,false),(4,false),(5,false)]⟩,
  ⟨[3,4],[(0,true),(1,true),(2,true),(5,true),(6,true)]⟩,
  ⟨[3,5],[(0,true),(1,true),(2,true),(4,false),(6,true)]⟩,
  ⟨[3,6],[(0,true),(1,true),(2,true),(4,false),(5,false)]⟩,
  ⟨[4,5],[(0,true),(1,true),(2,true),(3,true),(6,true)]⟩,
  ⟨[4,6],[(0,true),(1,true),(2,true),(3,true),(5,false)]⟩,
  ⟨[5,6],[(0,true),(1,true),(2,true),(3,true),(4,true)]⟩,
  ⟨[0,1,2,3],[(4,true),(5,true),(6,true)]⟩,
  ⟨[0,1,2,4],[(3,false),(5,true),(6,true)]⟩,
  ⟨[0,1,2,5],[(3,false),(4,false),(6,true)]⟩,
  ⟨[0,1,2,6],[(3,false),(4,false),(5,false)]⟩,
  ⟨[0,1,3,4],[(2,true),(5,true),(6,true)]⟩,
  ⟨[0,1,3,5],[(2,true),(4,false),(6,true)]⟩,
  ⟨[0,1,3,6],[(2,true),(4,false),(5,false)]⟩,
  ⟨[0,1,4,5],[(2,true),(3,true),(6,true)]⟩,
  ⟨[0,1,4,6],[(2,true),(3,true),(5,false)]⟩,
  ⟨[0,1,5,6],[(2,true),(3,true),(4,true)]⟩,
  ⟨[0,2,3,4],[(1,false),(5,true),(6,true)]⟩,
  ⟨[0,2,3,5],[(1,false),(4,false),(6,true)]⟩,
  ⟨[0,2,3,6],[(1,false),(4,false),(5,false)]⟩,
  ⟨[0,2,4,5],[(1,false),(3,true),(6,true)]⟩,
  ⟨[0,2,4,6],[(1,false),(3,true),(5,false)]⟩,
  ⟨[0,2,5,6],[(1,false),(3,true),(4,true)]⟩,
  ⟨[0,3,4,5],[(1,false),(2,false),(6,true)]⟩,
  ⟨[0,3,4,6],[(1,false),(2,false),(5,false)]⟩,
  ⟨[0,3,5,6],[(1,false),(2,false),(4,true)]⟩,
  ⟨[0,4,5,6],[(1,false),(2,false),(3,false)]⟩,
  ⟨[1,2,3,4],[(0,true),(5,true),(6,true)]⟩,
  ⟨[1,2,3,5],[(0,true),(4,false),(6,true)]⟩,
  ⟨[1,2,3,6],[(0,true),(4,false),(5,false)]⟩,
  ⟨[1,2,4,5],[(0,true),(3,true),(6,true)]⟩,
  ⟨[1,2,4,6],[(0,true),(3,true),(5,false)]⟩,
  ⟨[1,2,5,6],[(0,true),(3,true),(4,true)]⟩,
  ⟨[1,3,4,5],[(0,true),(2,false),(6,true)]⟩,
  ⟨[1,3,4,6],[(0,true),(2,false),(5,false)]⟩,
  ⟨[1,3,5,6],[(0,true),(2,false),(4,true)]⟩,
  ⟨[1,4,5,6],[(0,true),(2,false),(3,false)]⟩,
  ⟨[2,3,4,5],[(0,true),(1,true),(6,true)]⟩,
  ⟨[2,3,4,6],[(0,true),(1,true),(5,false)]⟩,
  ⟨[2,3,5,6],[(0,true),(1,true),(4,true)]⟩,
  ⟨[2,4,5,6],[(0,true),(1,true),(3,false)]⟩,
  ⟨[3,4,5,6],[(0,true),(1,true),(2,true)]⟩]


def marked (u : Shape) (p : Fin 7 × Bool) : ℤ := if p.2 then u p.1 else -u p.1

def layer (b : Fin 3) (s l : ℕ) (a : ℤ) (signs : List ℤ) : ℕ :=
  (((signs.sublistsLen l).map fun ds => freeSigns b s (2*(a+ds.sum)))).sum

def value (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (a : ℤ) : ℕ :=
  let s := g.singles.length
  if s≤j ∧ 2*j≤6+s then layer b s (j-s) a (g.doubles.map (marked u)) else 0

def groupValues (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (groups.map (fun g => value b j g (fun i=>orient (x i)) (alternating (g.singles.map x) - h))).sum

def mass (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (((shapeList x).sublistsLen j).map (supportHits b h)).sum

end WangEight.Even
