import WangEight.Physical
import WangEight.Reference

namespace WangEight.Physical
open WangEight.Words WangEight.Cuts WangEight.Prefix WangEight.Endpoints

private theorem letter_pair (a u v : ℤ) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) :
    let x := if u=1 then 2*a else 2*a-1
    let b := (2*a+u+v)/2
    level x = a ∧ (b=a ∨ b=a+direction x) ∧ 2*b=2*a+u+v ∧
      pair x = (2*(2*a),2*(2*a+u)) := by
  have h0 : (2*a)%2=0 := by omega
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    simp [level,pair,direction,h0] <;> omega

theorem list_walk (m : ℕ) (l : List ℤ) (a : ℤ) (hl : l.length=2*m)
    (bits : ∀ u∈l, u=1 ∨ u= -1) :
    ∃ (b : ℤ) (xs : List ℤ), xs.length=m ∧ 2*b=2*a+l.sum ∧
      heights l (2*a)=endpoints xs ∧ Walk m a b xs := by
  induction m generalizing l a with
  | zero =>
    have e : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨a,[],rfl,by simp,rfl,.nil a⟩
  | succ m ih =>
    obtain ⟨u,l,rfl⟩ := List.exists_cons_of_length_pos (l:=l) (by omega)
    obtain ⟨v,t,rfl⟩ := List.exists_cons_of_length_pos (l:=l) (by simp only [List.length_cons] at hl; omega)
    let x := if u=1 then 2*a else 2*a-1
    let c := (2*a+u+v)/2
    obtain ⟨hlv,hstep,hc,hpair⟩ := letter_pair a u v (bits u (by simp)) (bits v (by simp))
    change level x=a at hlv
    change c=a ∨ c=a+direction x at hstep
    change 2*c=2*a+u+v at hc
    change pair x=_ at hpair
    obtain ⟨b,xs,hx,hb,he,hw⟩ := ih t c (by simp only [List.length_cons] at hl; omega)
      (fun w h => bits w (by simp [h]))
    refine ⟨b,x::xs, by simp [hx], by simp only [List.sum_cons]; omega, ?_, ?_⟩
    · simp only [heights,endpoints,List.flatMap_cons,List.cons_append,List.nil_append,hpair] at *
      rw [←hc,he]
    · rw [←hlv]
      exact .take (by simpa only [hlv] using hstep) hw

private theorem spins_bits {n} (y : Word n) (a : ℤ) (ha : a ∈ spins y) : a=1 ∨ a= -1 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  unfold spin
  split <;> simp

theorem even_word_walk (m : ℕ) (y : Word (2*m)) :
    ∃ (h : ℤ) (xs : List ℤ), xs.length=m ∧ total y=2*h ∧
      heights (spins y) 0 = endpoints xs ∧ Walk m 0 h xs := by
  obtain ⟨h,xs,hx,hv,he,hw⟩ := list_walk m (spins y) 0 (by simp [spins]) (spins_bits y)
  exact ⟨h,xs,hx,by simpa [spins_sum] using hv.symm,by simpa using he,hw⟩

theorem odd_word_walk (m : ℕ) (y : Word (2*m+1)) (pos : 0 < total y)
    (last : y (Fin.last (2*m)) = 1) :
    ∃ (h : ℤ) (xs : List ℤ), 0≤h ∧ xs.length=m ∧ total y=2*h+1 ∧
      heights (spins y) 0 = endpoints xs ++ [4*h] ∧ Walk m 0 h xs := by
  let pre : Word (2*m) := fun i => y i.castSucc
  have splitSpins : spins y = spins pre ++ [1] := by
    unfold spins; rw [List.ofFn_succ']; simp [pre,List.concat_eq_append,last,spin]
  obtain ⟨h,xs,hx,hv,he,hw⟩ := even_word_walk m pre
  have ps : (spins pre).sum=2*h := (spins_sum _).trans hv
  have ht : total y=2*h+1 := by rw [←spins_sum,splitSpins]; simp [ps]
  refine ⟨h,xs,by omega,hx,ht,?_,hw⟩
  rw [splitSpins,heights_append,he,ps]; simp [heights,show 2*(2*h)=4*h by ring]

end WangEight.Physical
