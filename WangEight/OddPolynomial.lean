import WangEight.OddLarge

namespace WangEight.Odd

/-- Coefficients in the expansion at the first remaining unrestricted half-size. -/
def terms11 (d : ℕ → ℤ) : List ℤ := [
  720*d 1+1200*d 2+2160*d 3+4320*d 4+10080*d 5+30240*d 6,
  120*d 2+456*d 3+1452*d 4+4828*d 5+19524*d 6,
  24*d 3+162*d 4+862*d 5+5000*d 6,
  6*d 4+68*d 5+635*d 6,
  2*d 5+40*d 6,
  d 6]

theorem positive11 (d : ℕ → ℤ) (t : ℕ)
    (ok : (terms11 d).all (fun v=>decide (0≤v))=true) : 0≤weightedSum (t+11) d := by
  simp only [terms11,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ok
  have a0 : t+11-1-0=t+10 := by omega
  have a1 : t+11-1-1=t+9 := by omega
  have a2 : t+11-1-2=t+8 := by omega
  have a3 : t+11-1-3=t+7 := by omega
  have a4 : t+11-1-4=t+6 := by omega
  have a5 : t+11-1-5=t+5 := by omega
  have eq : weightedSum (t+11) d = (720*d 1+1200*d 2+2160*d 3+4320*d 4+10080*d 5+30240*d 6)+(120*d 2+456*d 3+1452*d 4+4828*d 5+19524*d 6)*(t:ℤ)^1+(24*d 3+162*d 4+862*d 5+5000*d 6)*(t:ℤ)^2+(6*d 4+68*d 5+635*d 6)*(t:ℤ)^3+(2*d 5+40*d 6)*(t:ℤ)^4+(d 6)*(t:ℤ)^5 := by
    norm_num [weightedSum,weight,WangEight.incidenceWeight,Nat.descFactorial_succ,Nat.factorial,a0,a1,a2,a3,a4,a5]
    ring
  rw [eq]
  positivity

def terms14 (d : ℕ → ℤ) : List ℤ := [
  720*d 1+1560*d 2+3744*d 3+10296*d 4+34320*d 5+154440*d 6,
  120*d 2+600*d 3+2586*d 4+12052*d 5+71394*d 6,
  24*d 3+216*d 4+1582*d 5+13145*d 6,
  6*d 4+92*d 5+1205*d 6,
  2*d 5+55*d 6,
  d 6]

theorem positive14 (d : ℕ → ℤ) (t : ℕ)
    (ok : (terms14 d).all (fun v=>decide (0≤v))=true) : 0≤weightedSum (t+14) d := by
  simp only [terms14,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ok
  have a0 : t+14-1-0=t+13 := by omega
  have a1 : t+14-1-1=t+12 := by omega
  have a2 : t+14-1-2=t+11 := by omega
  have a3 : t+14-1-3=t+10 := by omega
  have a4 : t+14-1-4=t+9 := by omega
  have a5 : t+14-1-5=t+8 := by omega
  have eq : weightedSum (t+14) d = (720*d 1+1560*d 2+3744*d 3+10296*d 4+34320*d 5+154440*d 6)+(120*d 2+600*d 3+2586*d 4+12052*d 5+71394*d 6)*(t:ℤ)^1+(24*d 3+216*d 4+1582*d 5+13145*d 6)*(t:ℤ)^2+(6*d 4+92*d 5+1205*d 6)*(t:ℤ)^3+(2*d 5+55*d 6)*(t:ℤ)^4+(d 6)*(t:ℤ)^5 := by
    norm_num [weightedSum,weight,WangEight.incidenceWeight,Nat.descFactorial_succ,Nat.factorial,a0,a1,a2,a3,a4,a5]
    ring
  rw [eq]
  positivity

def terms19 (d : ℕ → ℤ) : List ℤ := [
  720*d 1+2160*d 2+7344*d 3+29376*d 4+146880*d 5+1028160*d 6,
  120*d 2+840*d 3+5196*d 4+35772*d 5+323844*d 6,
  24*d 3+306*d 4+3262*d 5+40720*d 6,
  6*d 4+132*d 5+2555*d 6,
  2*d 5+80*d 6,
  d 6]

theorem positive19 (d : ℕ → ℤ) (t : ℕ)
    (ok : (terms19 d).all (fun v=>decide (0≤v))=true) : 0≤weightedSum (t+19) d := by
  simp only [terms19,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ok
  have a0 : t+19-1-0=t+18 := by omega
  have a1 : t+19-1-1=t+17 := by omega
  have a2 : t+19-1-2=t+16 := by omega
  have a3 : t+19-1-3=t+15 := by omega
  have a4 : t+19-1-4=t+14 := by omega
  have a5 : t+19-1-5=t+13 := by omega
  have eq : weightedSum (t+19) d = (720*d 1+2160*d 2+7344*d 3+29376*d 4+146880*d 5+1028160*d 6)+(120*d 2+840*d 3+5196*d 4+35772*d 5+323844*d 6)*(t:ℤ)^1+(24*d 3+306*d 4+3262*d 5+40720*d 6)*(t:ℤ)^2+(6*d 4+132*d 5+2555*d 6)*(t:ℤ)^3+(2*d 5+80*d 6)*(t:ℤ)^4+(d 6)*(t:ℤ)^5 := by
    norm_num [weightedSum,weight,WangEight.incidenceWeight,Nat.descFactorial_succ,Nat.factorial,a0,a1,a2,a3,a4,a5]
    ring
  rw [eq]
  positivity

def polyPass (b : Fin 3) (d : ℕ → ℤ) : Bool :=
  (if b=0 then terms19 d else if b=1 then terms14 d else terms11 d).all (fun v=>decide (0≤v))

theorem polyPass_sound (b : Fin 3) (d : ℕ → ℤ) (m : ℕ) (hm : startHigh b≤m)
    (ok : polyPass b d=true) : 0≤weightedSum m d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  fin_cases b
  · exact positive19 d t ok
  · exact positive14 d t ok
  · exact positive11 d t ok

end WangEight.Odd
