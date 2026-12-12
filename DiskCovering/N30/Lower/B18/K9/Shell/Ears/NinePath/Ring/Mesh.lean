module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Canonical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh
open scoped BigOperators

/-- Labels 0..17 preserve the original eighteen-owner circle, measured from
the shared owner. The two deleted tips are 1 and 17. Shells and deep sites
are 18..26 and 27..29 respectively. -/
structure Tri where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Inhabited

def s (i : Fin 9):=18+i.val
def d (j : Fin 3):=27+j.val
def slot (j : ℕ) := Fin.ofNat 9 (j+1)
def w (g : Fin 9→ℕ) (i : Fin 9):=g i+(if i=0 then 1 else 0)+(if i=1 then 1 else 0)
def step (g : Fin 9→ℕ) (i : Fin 9) (j : ℕ):=
  1+(if i=0 ∧ j+1=w g i then 1 else 0)+(if i=1 ∧ j=0 then 1 else 0)
def prefixSteps (g : Fin 9→ℕ) (i : Fin 9) (j : ℕ):=∑l∈Finset.range j,step g i l
def start (g : Fin 9→ℕ) (k : ℕ):=∑l∈Finset.range k,prefixSteps g (slot l) (w g (slot l))
def rim (g : Fin 9→ℕ) (k j : ℕ):=(start g k+prefixSteps g (slot k) j)%18

def shell (g : Fin 9→ℕ) (p : Fin 3) (k : ℕ) : List Tri:=
  let i:=slot k;let n:=w g i
  ((List.range n).map (fun j=>⟨rim g k j,rim g k (j+1),s i⟩))++
  [⟨rim g k n,s i,s (finRotate 9 i)⟩,⟨s i,s (finRotate 9 i),d (group p i)⟩]++
  (if junction p i then [⟨d (group p (i-1)),d (group p i),s i⟩] else [])

def all (g : Fin 9→ℕ) (p : Fin 3):=(List.range 9).flatMap (shell g p)++[⟨27,28,29⟩]

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring

def live : Finset (Fin 18):=Finset.univ\{1,17}
def after (j : Fin 18):Fin 18:=if j=0 ∨ j=16 then j+2 else j+1
def triangles (g : Fin 9→ℕ) (p : Fin 3):Finset Mesh.Tri:=(Mesh.all g p).toFinset
def inner : Finset ℕ:=(Finset.range 30).filter (18≤·)
def pair (x y : ℕ):ℕ×ℕ:=(min x y,max x y)
def large (i : Fin 18):Bool:=decide (i=0 ∨ i=16)

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
