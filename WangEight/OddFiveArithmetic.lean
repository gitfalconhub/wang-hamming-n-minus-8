import Lean.Elab.Tactic.Decide

/-! A small import suffices to replay these closed integer comparisons. -/
namespace WangEight.Odd.Five.Arithmetic

def topBlob : Nat := 0xaa491e91e79891e79879861291e79879861279861261248c91e79879861279861261248c79861261248c61248c48c30691e79879861279861261248c79861261248c61248c48c30679861261248c61248c48c30661248c48c30648c306306180

def coeff (a c d t : Int) : Bool := decide
  (0 ≤ 24*a+48*c+112*d+336*t ∧ 0 ≤ 6*c+30*d+146*t ∧ 0 ≤ 2*d+21*t)

def certify (a c d : Int) (five four : Option Nat) : Bool :=
  (List.range 128).all fun i =>
    let t := (topBlob >>> (6*i))%64
    t==0 || coeff a c d t ||
    match five with
    | none => false
    | some f =>
      let d' : Int := 2289-(((f >>> (16*i))%65536:Nat):Int)
      coeff a c d' t ||
      match four with
      | none => false
      | some g =>
        let c' : Int := 2415-(((g >>> (16*i))%65536:Nat):Int)
        coeff a c' d' t

end WangEight.Odd.Five.Arithmetic
