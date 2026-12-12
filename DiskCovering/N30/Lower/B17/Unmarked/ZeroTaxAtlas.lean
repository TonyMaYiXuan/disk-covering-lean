module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowMount
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource
public import DiskCovering.N30.Lower.B17.BareCollar.Exit
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowMount
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource
meta import DiskCovering.N30.Lower.B17.BareCollar.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
open DiskCovering.N30.Lower.B17.BareCollar
abbrev Cell := Finset ℕ
abbrev Cells := Finset Cell

def ten (m : Fin 1976) : Cells:=(Whole.Ten.TenLowMount.source m).image (Finset.image Fin.val)
def index : Whole.Eleven.ElevenGraph.Vertex→ℕ:=Sum.elim Fin.val (fun d=>11+d.val)
def eleven (m : Fin 664) : Cells:=(Whole.Eleven.ElevenGraph.triangles (Whole.Eleven.ElevenCatalog.base ⟨m.val,by have hi:=m.isLt;omega⟩)).image (Finset.image index)

def baseFaces (k : ℕ) (fs : Cells) := fs.filter fun f=>∃a∈f,k≤a
def shellCaps (k : ℕ) (fs : Cells) := fs.filter fun f=>∀a∈f,a<k
def live (k : ℕ) (fs : Cells) := (List.range k).filter fun a=>decide (∃f∈baseFaces k fs,a∈f)
def port (u : ℕ) := 13+u
def tag (v : ℕ) := min v 13
def rimCell (k i : ℕ) : Cell:={i,(i+1)%k,port i}
def collarCells (k : ℕ) (fs : Cells) : Cells:=fs∪(Finset.range k).image (rimCell k)

def triangles (n : ℕ) (fs : Cells) : List (ℕ×ℕ×ℕ):=
  (List.range n).flatMap fun a=>(List.range n).flatMap fun b=>
    (List.range n).filterMap fun c=>if a<b ∧ b<c ∧ ({a,b,c}:Cell)∈fs then some (a,b,c) else none

def capsList (k : ℕ) (fs : Cells) : List Cell:=
  (triangles k fs).map (fun (a,b,c)=>({a,b,c}:Cell))

def other (k : ℕ) (fs : Cells) (a b : ℕ) : ℕ:=
  if b=(a+1)%k then port a else
  ((List.range k).find? fun v=>decide (v≠a ∧ v≠b ∧ ({a,b,v}:Cell)∈fs)).getD 99

def word (k : ℕ) (fs : Cells) : List ℕ:=
  let body:=live k fs
  body++(List.range (13-k)).map (k+·)++(body.zip (body.tail++body.take 1)).map (fun (a,b)=>other k fs a b)

def project (name : List ℕ) (f : Face) : Cell:={name.getD f.a.val 99,name.getD f.b.val 99,name.getD f.c.val 99}
def reads (k : ℕ) (fs : Cells) (i : Fin 107) : Bool:=
  let s:=word k fs
  let bareCells:=(faces (bare i).val).map (project s)
  decide (bareCells.toFinset=baseFaces k fs)

def find (k : ℕ) (fs : Cells) : Fin 107:=((List.finRange 107).find? (reads k fs)).getD 0

def TrueAtlas (k : ℕ) (fs : Cells) :=
  let r:=find k fs
  let names:=word k fs
  let f:=(faces (bare r).val).map (project names)
  let g:=(faces (plus r).val).map (project names)
  f.toFinset=baseFaces k fs ∧ (f.map (Finset.image tag)).Nodup ∧
    (g.map (Finset.image tag)).Nodup ∧ ∀s∈g,s∈collarCells k fs

instance (k : ℕ) (fs : Cells) : Decidable (TrueAtlas k fs) := by unfold TrueAtlas; infer_instance

def proper (k : ℕ) (fs : Cells) : Bool := decide (TrueAtlas k fs)

set_option maxRecDepth 50000 in
private theorem checkedTen : ∀m : Fin 1976,proper 10 (ten m)=true:=by native_decide
set_option maxRecDepth 50000 in
private theorem checkedEleven : ∀m : Fin 664,proper 11 (eleven m)=true:=by native_decide

theorem ten_atlas (m : Fin 1976) : TrueAtlas 10 (ten m):=of_decide_eq_true (checkedTen m)
theorem eleven_atlas (m : Fin 664) : TrueAtlas 11 (eleven m):=of_decide_eq_true (checkedEleven m)

end DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
