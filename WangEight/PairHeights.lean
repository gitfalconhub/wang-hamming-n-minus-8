import WangEight.WordScan
import WangEight.Normalization

namespace WangEight.Prefix
open WangEight.Words WangEight.Cuts WangEight.Endpoints

theorem heights_append (l t : List ℤ) (p : ℤ) :
    heights (l++t) p = heights l p ++ heights t (p+l.sum) := by
  induction l generalizing p with
  | nil => simp [heights]
  | cons a l ih => simp [heights, ih, add_assoc]

private theorem binary_pair (p a : ℤ) (hp : p%2=0) (ha : a=1 ∨ a= -1) :
    pair (if a=1 then p else p-1) = (2*p,2*(p+a)) := by
  rcases ha with rfl|rfl
  · simp [pair,direction,hp]; omega
  · have hm : (p-1)%2≠0 := by omega
    simp [pair,direction,hm]; omega

/-- Any even-length spin sequence, starting at even prefix level p, has
doubled heights given by genuine paired midpoints in their original order. -/
theorem even_list_pairs (m : ℕ) (l : List ℤ) (p : ℤ) (hp : p%2=0)
    (hl : l.length=2*m) (bits : ∀ a∈l, a=1 ∨ a= -1) :
    ∃ xs : List ℤ, xs.length=m ∧ heights l p = endpoints xs := by
  induction m generalizing l p with
  | zero =>
    have e : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨[],rfl,rfl⟩
  | succ m ih =>
    obtain ⟨a,l,rfl⟩ := List.exists_cons_of_length_pos (l:=l) (by omega)
    obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=l) (by simp only [List.length_cons] at hl; omega)
    have ha := bits a (by simp)
    have hc := bits c (by simp)
    have hp' : (p+a+c)%2=0 := by rcases ha with e|e <;> rcases hc with f|f <;> omega
    obtain ⟨xs,hx,hh⟩ := ih t (p+a+c) hp' (by simp only [List.length_cons] at hl; omega)
      (fun u hu => bits u (by simp [hu]))
    refine ⟨(if a=1 then p else p-1)::xs, by simp [hx], ?_⟩
    simp only [heights, endpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      binary_pair p a hp ha] at *
    rw [hh]

private theorem spins_binary {n} (y : Word n) (a : ℤ) (ha : a ∈ spins y) : a=1 ∨ a= -1 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  unfold spin
  split <;> simp

theorem spins_sum {n} (y : Word n) : (spins y).sum = total y := by
  simp [spins,total,List.sum_ofFn]

theorem even_pair_representation (m : ℕ) (y : Word (2*m)) :
    ∃ (h : ℤ) (xs : List ℤ), xs.length=m ∧ total y = 2*h ∧
      heights (spins y) 0 = endpoints xs := by
  obtain ⟨xs,hx,he⟩ := even_list_pairs m (spins y) 0 (by decide)
    (by simp [spins]) (spins_binary y)
  have hs := WangEight.Normalization.total_eq y
  change total y = _ at hs
  push_cast at hs
  exact ⟨total y/2, xs, hx, by omega, he⟩

theorem odd_pair_representation (m : ℕ) (y : Word (2*m+1)) (pos : 0 < total y)
    (last : y (Fin.last (2*m)) = 1) :
    ∃ (h : ℤ) (xs : List ℤ), 0 ≤ h ∧ xs.length=m ∧ total y = 2*h+1 ∧
      heights (spins y) 0 = endpoints xs ++ [4*h] := by
  let pre : Word (2*m) := fun i => y i.castSucc
  have splitSpins : spins y = spins pre ++ [1] := by
    unfold spins
    rw [List.ofFn_succ']
    simp [pre, List.concat_eq_append,last,spin]
  obtain ⟨xs,hx,he⟩ := even_list_pairs m (spins pre) 0 (by decide)
    (by simp [spins]) (spins_binary pre)
  have hs := WangEight.Normalization.total_eq y
  change total y = _ at hs
  push_cast at hs
  let h := (total y-1)/2
  have hz : total y = 2*h+1 := by dsimp [h]; omega
  have preSum : (spins pre).sum = 2*h := by
    have := spins_sum y
    rw [splitSpins,List.sum_append] at this
    simp only [List.sum_cons,List.sum_nil,add_zero] at this
    omega
  refine ⟨h,xs, by omega,hx,hz,?_⟩
  rw [splitSpins,heights_append,he,preSum]
  simp [heights,show 2*(2*h)=4*h by ring]

end WangEight.Prefix
