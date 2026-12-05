module

public import DiskCovering.N24.Lower.B15.SharpTables
public import DiskCovering.N24.Lower.B15.Stresses.Catalog
public import DiskCovering.N24.Lower.B14.CentralWire

@[expose] public section

namespace DiskCovering.N24.B15.Rings
open Candidate SharpMap B14.CentralWire

abbrev RingFace := Fin 24 × Fin 24 × Fin 24
def faceCode (a b c : Fin 24) := B14.AnnularPacket.code a.val b.val c.val
def label15 (n : ℕ) : Fin 15 := ⟨n%15,Nat.mod_lt _ (by decide)⟩
def label24 (n : ℕ) : Fin 24 := ⟨n%24,Nat.mod_lt _ (by decide)⟩

structure Move where
  negative : Bool
  ownerCut : Fin 15
  shellCut : Fin 8
  deriving Inhabited

def Move.owner (m : Move) (v : Fin 15) :=
  label15 (if m.negative then m.ownerCut.val+15-v.val else m.ownerCut.val+v.val)

def Move.site (m : Move) (v : Fin 24) : Fin 24 :=
  if h : v.val<15 then (m.owner ⟨v.val,h⟩).castLE (by decide)
  else if v.val<23 then label24 (15+(m.shellCut.val+(if m.negative then 23-v.val else v.val-15))%8)
  else v

structure Graph where
  word : List ℕ
  faces : List ℕ
  kind : ℕ
  index : ℕ
  frame : Move
  fills : List ℕ
  deriving Inhabited

def readGraph : CompactData.Reader Graph := fun c=>do
  let (w,c) ← CompactData.readMany CompactData.readNat 8 c
  let (g,c) ← CompactData.readMany CompactData.readNat 31 c
  let (k,c) ← CompactData.readNat c
  let (i,c) ← CompactData.readNat c
  let (sg,c) ← CompactData.readNat c
  let (o,c) ← SharpPacket.readFin 15 c
  let (s,c) ← SharpPacket.readFin 8 c
  let (fills,c) ← CompactData.readList CompactData.readNat c
  if sg≤1 then return (⟨w,g,k,i,⟨sg==1,o,s⟩,fills⟩,c) else none

/-- A common labeling of the original 31-face annulus, with one physical
boundary cut and its orientation. -/
structure Placed {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hb : D.B=15) (source : List ℕ) where
  site : Fin 24 → Fin D.m
  cut : Fin 15
  reversed : Bool
  owner : ∀ j : Fin 15,site (j.castLE (by decide)) =
    D.boundary.owner (port D hb (if reversed then cut.val+15-j.val else cut.val+j.val))
  faces : ∀ a b c,faceCode a b c∈source →
    ∃ f : D.Face,site a∈f.val ∧ site b∈f.val ∧ site c∈f.val

def sharpOK (g : Graph) (i : Fin 10) :=
  (SharpOriginal.faces i).all fun fs =>
    match fs with
    | [a,b,c] => g.faces.contains (faceCode (g.frame.site a) (g.frame.site b) (g.frame.site c))
    | _ => false

noncomputable section
variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {hb : D.B=15}

theorem Placed.move_owner {fs : List ℕ} (P : Placed D hb fs) (m : Move) :
    ∃ (cut : Fin 15) (rev : Bool), ∀ j : Fin 15, P.site (m.site (j.castLE (by decide))) =
      D.boundary.owner (port D hb (if rev then cut.val+15-j.val else cut.val+j.val)) := by
  let cut := label15 (if P.reversed then P.cut.val+15-m.ownerCut.val else P.cut.val+m.ownerCut.val)
  refine ⟨cut,xor P.reversed m.negative,?_⟩
  intro j
  have js : m.site (j.castLE (by decide))=(m.owner j).castLE (by decide) := by
    simp only [Move.site,Fin.val_castLE,dite_eq_left j.isLt]
  rw [js,P.owner]
  apply congrArg D.boundary.owner
  apply Fin.ext
  have a:=P.cut.isLt
  have b:=m.ownerCut.isLt
  have c:=j.isLt
  cases r : P.reversed <;> cases s : m.negative <;>
    simp only [cut,SharpMap.port,label15,Move.owner,r,s,Bool.false_eq_true,ite_false,ite_true,
      Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false] <;> omega

theorem Placed.sharp (g : Graph) (i : Fin 10) (P : Placed D hb g.faces)
    (ok : sharpOK g i=true) : radius≤D.rho := by
  obtain ⟨cut,rev,owner⟩:=P.move_owner g.frame
  apply SharpOriginal.radius_le_of_table D hb i
  refine ⟨fun j=>P.site (g.frame.site j),cut,rev,owner,?_⟩
  intro fs mem
  have z := List.all_eq_true.mp ok fs mem
  rcases fs with _|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩ <;> try contradiction
  cases rest with
  | cons => contradiction
  | nil =>
    obtain ⟨f,fa,fb,fc⟩:=P.faces _ _ _ (List.contains_iff_mem.mp z)
    refine ⟨f,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> assumption

end
end DiskCovering.N24.B15.Rings
