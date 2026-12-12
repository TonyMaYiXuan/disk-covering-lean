module

public import DiskCovering.N30.Lower.Classification.OwnerBounds
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open Root (upperRadius)

open scoped BigOperators
abbrev Word := Fin 10→Fin 3
abbrev Node := Fin 85
abbrev Network := Fin 152→Node×Node
def node (k : ℕ) : Node := ⟨k%85,Nat.mod_lt _ (by decide)⟩

def before (t : Word) (k : ℕ) : ℕ :=
  ((List.range k).map (fun j=>(t ⟨j%10,Nat.mod_lt _ (by decide)⟩).val)).sum

def receiver (t : Word) (p : ℕ) : Fin 10 :=
  ((List.finRange 10).find? (fun i=>decide (p<before t (i.val+1)))).getD 0

def apex (s : Fin 3) (i : ℕ) : ℕ :=
  if i<4 then 42 else if i<4+s.val then 43 else if i<8+s.val then 44 else 43

/-- In order: sixteen SOO, ten SSO, ten DSS, two XY-S and two YZ-S. -/
def face (s : Fin 3) (t : Word) (f b : ℕ) : Node := node (
  if f<16 then
    if b=0 then 16+f else if b=1 then 16+(f+1)%16 else 32+(receiver t f).val
  else if f<26 then
    let j:=f-16
    if b=0 then 32+j else if b=1 then 32+(j+1)%10 else 16+(before t (j+1))%16
  else if f<36 then
    let j:=f-26
    if b=0 then 32+j else if b=1 then 32+(j+1)%10 else apex s j
  else if f<38 then
    if b=0 then 42 else if b=1 then 43 else if f=36 then 32 else 36
  else
    if b=0 then 43 else if b=1 then 44 else if f=38 then 32+(4+s.val)%10 else 32+(8+s.val)%10)

def edge (s : Fin 3) (t : Word) (k : Fin 152) : Node×Node :=
  if k.val<32 then (node (k.val/2),node (16+(k.val/2+k.val%2)%16))
  else let f:=(k.val-32)/3
       (node (45+f),face s t f ((k.val-32)%3))
def edges (s : Fin 3) (t : Word) := List.ofFn (edge s t)

/-- All turns are measured in revolutions. The jump closes the cyclic list of
sixteen consecutive switches of the same oriented circle partition. -/
noncomputable def gap (pins : Fin 16→ℝ) (i : Fin 16) :=
  pins (i+1)-pins i+(if i + 1 < i then 1 else 0)
noncomputable def circle (a : ℝ) : Point := (Real.cos a,Real.sin a)

structure System (s : Fin 3) (t : Word) where
  z : Node→Point
  pins : Fin 16→ℝ
  pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*pins i)
  bounds : ∀ i,0≤gap pins i ∧ gap pins i≤7/100
  rod : ∀ e∈edges s t,sqDist (z e.1) (z e.2)≤upperRadius^2

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
