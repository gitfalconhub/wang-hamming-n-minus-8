import WangEight.EvenGroups

namespace WangEight.Even

abbrev Index := Fin 7

def consSingle (i : Index) (g : Group) : Group := ⟨i::g.singles,g.doubles⟩
def consDouble (i : Index) (v : Bool) (g : Group) : Group := ⟨g.singles,(i,v)::g.doubles⟩

def choices : List Index → ℕ → ℕ → List Group
  | [], s,u => if s%2=0 ∧ u≤6 then [⟨[],[]⟩] else []
  | i::is,s,u =>
    ((choices is (s+1) (u+1)).map (consSingle i)) ++
    ((choices is s (u+2)).map (consDouble i (decide (s%2=0))))

def singlesScore (x : Shape) : ℕ → List Index → ℤ
  | _, [] => 0
  | s, i::is => phase s*(2*x i+1)+singlesScore x (s+1) is

def evalGroup (b : Fin 3) (x : Shape) (s : ℕ) (z : ℤ) (g : Group) : ℕ :=
  freeSigns b (s+g.singles.length)
    (z+singlesScore x s g.singles+2*((g.doubles.map (marked (fun i=>orient (x i)))).sum))

theorem eval_single (b : Fin 3) (x : Shape) (s : ℕ) (z : ℤ) (i : Index) (g : Group) :
    evalGroup b x s z (consSingle i g) =
      evalGroup b x (s+1) (z+phase s*(2*x i+1)) g := by
  unfold evalGroup consSingle
  simp only [List.length_cons,singlesScore]
  congr 1 <;> omega

theorem eval_double (b : Fin 3) (x : Shape) (s : ℕ) (z : ℤ) (i : Index) (g : Group) :
    evalGroup b x s z (consDouble i (decide (s%2=0)) g) =
      evalGroup b x s (z-2*phase s*orient (x i)) g := by
  unfold evalGroup consDouble
  simp only [List.map_cons,List.sum_cons,marked,phase]
  split <;> rename_i h
  all_goals (simp_all; ring_nf)

theorem choices_score (b : Fin 3) (x : Shape) (l : List Index) (s u : ℕ) (z : ℤ) :
    raw b (l.map x) s u z = ((choices l s u).map (evalGroup b x s z)).sum := by
  induction l generalizing s u z with
  | nil =>
    simp only [List.map_nil,raw,choices]
    split <;> simp [evalGroup,singlesScore]
  | cons i is ih =>
    simp only [List.map_cons,raw,choices,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,eval_single,eval_double,ih]

def indices : List Index := [0,1,2,3,4,5,6]

def bySupport (j : ℕ) : List Group := (indices.sublistsLen j).flatMap (fun t => choices t 0 0)

def extend (j : ℕ) (g : Group) : List Group :=
  if g.singles.length≤j ∧ 2*j≤6+g.singles.length then
    (g.doubles.sublistsLen (j-g.singles.length)).map (fun d => ⟨g.singles,d⟩)
  else []

def bySingles (j : ℕ) : List Group := groups.flatMap (extend j)

private theorem flatSum {α β : Type*} (l : List α) (f : α→List β) (g : β→ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem support_form (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) :
    mass b h x j = ((bySupport j).map (evalGroup b x 0 (-2*h))).sum := by
  rw [mass,bySupport,flatSum,show shapeList x=indices.map x by rfl,sublistsLen_map_eq]
  simp only [List.map_map,Function.comp_def,supportHits_eq_raw,choices_score]

theorem even_single_score (x : Shape) (xs : List Index) (hs : xs.length%2=0) :
    singlesScore x 0 xs=2*alternating (xs.map x) := by
  have aux (s : ℕ) (l : List Index) :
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
  simp [aux,phase,hs]

theorem extend_score (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (g : Group)
    (hs : g.singles.length%2=0) :
    ((extend j g).map (evalGroup b x 0 (-2*h))).sum =
      value b j g (fun i=>orient (x i)) (alternating (g.singles.map x)-h) := by
  unfold extend value
  dsimp only
  split
  · simp only [List.map_map, Function.comp_def,evalGroup,Nat.zero_add,even_single_score x _ hs,
      layer, sublistsLen_map_eq]
    congr 1
    apply List.map_congr_left
    intro d _
    congr 1
    ring
  · rfl

private theorem even_group_lengths : groups.all (fun g => decide (g.singles.length%2=0)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem regroup_permutations : ∀ j : Fin 6, 1≤j.val → (bySupport j.val).Perm (bySingles j.val) := by
  decide +kernel

theorem mass_grouped (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j) (hj' : j≤5) :
    mass b h x j = groupValues b h x j := by
  rw [support_form, ((regroup_permutations ⟨j,by omega⟩ hj).map (evalGroup b x 0 (-2*h))).sum_eq,
    bySingles,flatSum,groupValues]
  congr 1
  apply List.map_congr_left
  intro g hg
  exact extend_score b h x j g (of_decide_eq_true (List.all_eq_true.mp even_group_lengths _ hg))

end WangEight.Even
