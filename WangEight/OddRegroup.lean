import WangEight.OddGroups
import WangEight.EvenRegroup

/-! The two ways of enumerating a rank have identical signed descriptors. -/
namespace WangEight.Odd.Regroup
open WangEight.Even (Index consSingle consDouble singlesScore phase alternating marked indices)

def choices : List Index → ℕ → ℕ → List Group
  | [], s,u => if u+s%2≤6 then [⟨[],[]⟩] else []
  | i::is,s,u =>
    ((choices is (s+1) (u+1)).map (consSingle i)) ++
    ((choices is s (u+2)).map (consDouble i (decide (s%2=0))))

def evaluate (b : Fin 3) (h : ℤ) (x : Shape) (s : ℕ) (z : ℤ) (g : Group) : ℕ :=
  let r := s+g.singles.length
  hit (2*b.val+1) r (z+singlesScore x s g.singles+
    2*((g.doubles.map (marked (fun i=>direction (x i)))).sum)+if r%2=1 then 4*h else 0)

theorem single (b : Fin 3) (h : ℤ) (x : Shape) (s : ℕ) (z : ℤ) (i : Index) (g : Group) :
    evaluate b h x s z (consSingle i g) =
    evaluate b h x (s+1) (z+phase s*(2*x i+1)) g := by
  simp only [evaluate,consSingle,singlesScore,List.length_cons,
    show s+(g.singles.length+1)=s+1+g.singles.length by omega]
  congr 1
  ring

theorem double (b : Fin 3) (h : ℤ) (x : Shape) (s : ℕ) (z : ℤ) (i : Index) (g : Group) :
    evaluate b h x s z (consDouble i (decide (s%2=0)) g) =
    evaluate b h x s (z-2*phase s*direction (x i)) g := by
  unfold evaluate consDouble
  simp only [List.map_cons,List.sum_cons,marked,phase]
  split <;> rename_i hs
  all_goals (simp_all; congr 1; ring)

theorem flip (s : ℕ) : -phase s=phase (s+1) := by
  by_cases e : s%2=0
  · simp [phase,e,show (s+1)%2≠0 by omega]
  · simp [phase,e,show (s+1)%2=0 by omega]

theorem choices_score (b : Fin 3) (h : ℤ) (x : Shape) (l : List Index) (s u : ℕ) (z : ℤ) :
    patternHits (2*b.val+1) h (l.map x) s u (phase s) z =
    ((choices l s u).map (evaluate b h x s z)).sum := by
  induction l generalizing s u z with
  | nil =>
    simp only [List.map_nil,patternHits,choices]
    split <;> simp [evaluate,singlesScore]
  | cons i is ih =>
    simp only [List.map_cons,patternHits,choices,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,single,double,flip,ih]

def bySupport (j : ℕ) : List Group := (indices.sublistsLen j).flatMap (fun t=>choices t 0 0)

def extend (j : ℕ) (g : Group) : List Group :=
  if g.singles.length≤j ∧ 2*j+g.singles.length%2≤6+g.singles.length then
    (g.doubles.sublistsLen (j-g.singles.length)).map (fun d=>⟨g.singles,d⟩)
  else []

def bySingles (j : ℕ) : List Group := groups.flatMap (extend j)

private theorem flatSum {α β : Type*} (l : List α) (f : α→List β) (g : β→ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem support_form (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) :
    mass b h x j = ((bySupport j).map (evaluate b h x 0 (-(2*h+1)))).sum := by
  rw [mass,bySupport,flatSum,show shapeList x=indices.map x by rfl,WangEight.Even.sublistsLen_map_eq]
  simp only [List.map_map,Function.comp_def,supportHits,
    show (-1:ℤ)=phase 0 by rfl,choices_score]

private theorem singles_score (s : ℕ) (x : Shape) (l : List Index) :
      singlesScore x s l = phase s * (-2*alternating (l.map x)+(l.length%2:ℕ)) := by
  induction l generalizing s with
  | nil => simp [singlesScore,alternating]
  | cons a l ih =>
    rw [singlesScore,ih]
    simp only [List.map_cons,List.length_cons,alternating]
    by_cases he : s%2=0 <;> by_cases hl : l.length%2=0
    all_goals
      have Hs : (s+1)%2 = (if s%2=0 then 1 else 0) := by split <;> omega
      have Hl : (l.length+1)%2 = (if l.length%2=0 then 1 else 0) := by split <;> omega
      simp_all [phase]; omega

theorem extend_score (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (g : Group) :
    ((extend j g).map (evaluate b h x 0 (-(2*h+1)))).sum =
      groupValue b j g (fun i=>direction (x i))
        (halfOffset g.singles.length h (alternating (g.singles.map x))) := by
  unfold extend groupValue
  dsimp only
  split
  · simp only [List.map_map, Function.comp_def,evaluate,Nat.zero_add,singles_score,
      layer,WangEight.Even.sublistsLen_map_eq]
    congr 1
    apply List.map_congr_left
    intro d _
    congr 1
    by_cases e : g.singles.length%2=0
    · simp [phase,halfOffset,e]; ring
    · have ep : g.singles.length%2=1 := by omega
      simp [phase,halfOffset,ep]; ring
  · rfl

private def tagged (gs : List Group) : List (ℕ × Group) := gs.map fun g =>
  let sm := (g.singles.map (fun i => 2^i.val)).sum
  let dm := (g.doubles.map (fun p => 2^p.1.val)).sum
  (128*sm+dm,g)

private def radix : ℕ → List (ℕ × Group) → List (ℕ × Group)
  | 0, xs => xs
  | k+1, xs =>
    let rows := radix k xs
    let pred := fun t : ℕ × Group => !t.1.testBit k
    rows.filter pred ++ rows.filter (fun t => !pred t)

private theorem radix_perm (k : ℕ) (xs : List (ℕ × Group)) : (radix k xs).Perm xs := by
  induction k with
  | zero => rfl
  | succ k ih => exact (List.filter_append_perm _ _).trans ih

private def ordered (gs : List Group) : List (ℕ × Group) := radix 14 (tagged gs)

private theorem sorted_perm (a b : List Group) (eq : ordered a = ordered b) : a.Perm b := by
  have pa : (tagged a).Perm (ordered a) := (radix_perm 14 _).symm
  have pb : (ordered b).Perm (tagged b) := radix_perm 14 _
  rw [←eq] at pb
  have p := pa.trans pb
  simpa [tagged,Function.comp_def] using p.map Prod.snd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem sorted_rows : ∀ j : Fin 6, 1≤j.val → ordered (bySupport j.val) = ordered (bySingles j.val) := by
  decide +kernel

private theorem permutations (j : Fin 6) (hj : 1≤j.val) : (bySupport j.val).Perm (bySingles j.val) :=
  sorted_perm _ _ (sorted_rows j hj)

theorem mass_grouped (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j) (hj' : j≤5) :
    mass b h x j = groupValues b h x j := by
  rw [support_form, ((permutations ⟨j,by omega⟩ hj).map (evaluate b h x 0 (-(2*h+1)))).sum_eq,
    bySingles,flatSum,groupValues]
  congr 1
  apply List.map_congr_left
  intro g _
  exact extend_score b h x j g

end WangEight.Odd.Regroup
