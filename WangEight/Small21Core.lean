import Lean.Elab.Tactic.Decide

/-! Length-21 arithmetic. Every integer constant below is checked against the
word-count recurrence in Small21Conversion. The isolated numeric modules only
need Lean's arithmetic kernel. -/
namespace WangEight.Small21Core

structure State where
  onZero : Nat
  onOne : Nat
  fresh : Nat

def initial : State := ⟨1,1,1⟩
def B : Nat := 0x200002
def J : Nat := 0x4000580039c018100724c19b7848dd4a68c138469e5c32777dab0e62777d9e5c3138468a68c048dd419b780724c018100039c000580000400000
def M : Nat := 0x1001340b8b2996b2b0d8ecab36ee509fde833f070aac29ac78a2b985201a8188771bc43649c86d0967e87ed13f7f42297de5383cde46a54b859db29fbcd628f7296860819b3246d0310e016913fe36c7626a960dae01e007243d9a5d68b83aa21bb3f7ca32fd33a9a14410a7a8f2c88190988d4787503ba16015d088e4d058e9aa08123c9257450d8caf7a563c859bffc340922cb1d2dcadc2221595e2465bb21dbff9a422e5d4d5a5621bc6226e12c2658614a024536f15d94919a275b3da06d423cf9de1790af281c744f9ae77f5dd717d2431c570f217b01f2c57659cfedc8062b965295cf66c6542129662af083487e27cc6138ec7e6a27b404451170cee8b63399cf521d77f0f898e52fa884c01fc28264e5a316b3114f001f22930db28f3dd40d89cd062d89cb2fea335387c7ba13be180f29a69db308e1fc63acc48a3f2b2f647498d0796cb45c049976fc47c5b229bd99f48efdebd005fac56d01e6cd756a2f9db2995fe8f150466b36402341bb75f22de9d987a7682482279c1d6cbead65aab2fb3e718709ac7dd49315459fa7073fe186af1cec86559acf273f31998cdb0e9a4d0030854d5c48c084a38ce5776b5807a8185407989554e0107e942e21a466fbc888b7491faea47a3208f2639d4e65fd52a1dcf5e7952004411fb4e68480e43127289f2b32abc00b4ae2a27d1f4d0e1076137c38d8f05152be670e94412f55db6fdb381a444db9291f00a32b206edad235466183d52c3acd892f985c6f583e7b0b6019783a823ed985a5b507f85daee738aebe6c32d2efe5d797479934314f6becc149db107357086a84e189d6d7280f053b4b7b40f66250b96b85d464c54342c890ec1e385938f051a3375f3601f3d2ff067ea3f50b83dcc515b153ed155130d932eabbead99ff3c8501b90f4e8a0e88bf3a3d89b32ecf692e5365b46aea91e6df44ab26fb239163b63499411c3003f526ea5b2dcbb973839999342e05ea15f8d5dd6c73e411b9422bf76f63b9bc0f3c0bd7ff05ac1061fca6663fcc0990c57e04d5f56b131e7e73c562e2caa6540c3e8eaba49995540b8ae001340000100000000000000000000000000000000000000000000000000000000000000000000000000000
def q : Nat := 0x4000580039c018100724c19b7848dd4a68c138469e5c32777dab0e62777d9e5c3138468a68c048dd419b780724c018100039c0005800003fffff
def t : Nat := 0x200001
def ball9 : Nat := 0x400028000b4001e000348003f000348001e0000b4000280000400
def ball8 : Nat := 0x20001200048000a8000fc000fc000a800048000120000200
def ball7 : Nat := 0x1000080001c0003800046000380001c000080000100
def limit9 : Nat := 0xa2702
def limit8 : Nat := 0x5f9f3
def limit7 : Nat := 0x30074

def left (s : State) : State :=
  let c := B*s.onOne
  ⟨s.onZero+J*c,J*s.onZero+c,s.onZero+c⟩

def right (s : State) : State :=
  let a := B*s.onZero
  ⟨a+J*s.onOne,J*a+s.onOne,a+s.onOne⟩

def okay (s : State) : Bool :=
  let x := s.fresh % M % q
  decide (x % ball9 % t ≤ limit9) && (decide (x % ball8 % t ≤ limit8) &&
    decide (x % ball7 % t ≤ limit7))

def explore : Nat → State → Bool
  | 0, s => okay s
  | n+1, s => explore n (left s) && explore n (right s)

theorem split (r : Nat) (s : State)
    (lo : explore r (left s)=true) (hi : explore r (right s)=true) :
    explore (r+1) s=true := Bool.and_eq_true_iff.mpr ⟨lo,hi⟩

end WangEight.Small21Core
