module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusMotion
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusMotion

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords
open DiskCovering.Geometry.Basic (length)
open NineAnnulus.Chart NineAnnulus.Prices
open scoped Fin.NatCast

abbrev Digit := Fin 6
abbrev Digits := List Digit

def group (d : Digit) : List Nat := match d.val with
  | 0=>[1] | 1=>[1,1] | 2=>[2] | 3=>[1,1,1] | 4=>[2,1] | _=>[1,2]
def mass (d : Digit) := (group d).sum
def fee (d : Digit) := (group d).count 2
def massOf (ds : Digits) := (ds.map mass).sum
def feeOf (ds : Digits) := (ds.map fee).sum
def codes (ds : Digits) : Nat := ds.foldl (fun n d =>6*n+d.val) 0
def digitAt (ds : Digits) (i : Fin 9) : Digit := ds.getD i.val 0
def word (ds : Digits) : Word := fun i=>group (digitAt ds i)
def reversed (d : Digit) : Digit := if d=4 then 5 else if d=5 then 4 else d
def read (ds : Digits) (s : Fin 9) (b : Bool) : Digits := (List.finRange 9).map fun i=>
  if b then reversed (digitAt ds (s-i)) else digitAt ds (s+i)
def score (ds : Digits) : Nat := codes ds+(if 0<fee (ds.getD 0 0) then 6^9 else 0)
def motions := (List.finRange 9).flatMap fun s=>[(s,false),(s,true)]
def best (ds : Digits) : Fin 9×Bool := motions.foldl (fun m v=>
  if score (read ds m.1 m.2)<score (read ds v.1 v.2) then v else m) (0,false)
def canonical (ds : Digits) : Digits := let m:=best ds; read ds m.1 m.2
def gauge (ds : Digits) : Gauge :=
  let m:=best ds
  let n:=m.1.val+(if m.2 then 1 else 0)
  ⟨((ds.take n).map mass).sum,m.1,m.2⟩
def special (ds : Digits) := decide (feeOf ds=0 ∧ (ds.filter (fun d=>mass d=3)).length≤1)

def suffix : Nat→Nat→Nat→List Digits
  | 0,cap,_=>if cap=0 then [[]] else []
  | n+1,cap,ears=>(List.finRange 6).flatMap fun d=>
    if mass d≤cap ∧ fee d≤ears then (suffix n (cap-mass d) (ears-fee d)).map (d::·) else []
def header (ds : Digits) := 6*(ds.getD 0 0).val+(ds.getD 1 0).val
def candidates (h : Nat) : List Digits :=
  let a : Digit := (h/6:ℕ)
  let b : Digit := (h%6:ℕ)
  (suffix 7 (17-(mass a+mass b)) (2-(fee a+fee b))).map (fun rest=>a::b::rest)
def charged (h : Nat) := (candidates h).filter fun ds=>canonical ds==ds && !special ds

theorem suffix_mem (ds : Digits) (ears : Nat) (h : feeOf ds≤ears) :
    ds∈suffix ds.length (massOf ds) ears := by
  induction ds generalizing ears with
  | nil=>simp [suffix,massOf]
  | cons d tail ih=>
    have sum : massOf (d::tail)=mass d+massOf tail:=by simp [massOf]
    have feeEq:feeOf (d::tail)=fee d+feeOf tail:=by simp [feeOf]
    rw [feeEq] at h
    have tailMem:=ih (ears-fee d) (by omega)
    simp only [List.length_cons,sum,suffix,List.mem_flatMap]
    refine ⟨d,by simp,?_⟩
    have valid : mass d≤mass d+massOf tail ∧ fee d≤ears:=by omega
    simp only [valid,Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨tail,tailMem,rfl⟩

theorem candidates_mem (ds : Digits) (len : ds.length=9) (sum : massOf ds=17) (cap : feeOf ds≤2) :
    header ds<36 ∧ ds∈candidates (header ds) := by
  rcases ds with _|⟨a,ds⟩
  · simp at len
  rcases ds with _|⟨b,r⟩
  · simp at len
  have hd:header (a::b::r)=6*a.val+b.val:=rfl
  have ab : ∀a b : Digit,6*a.val+b.val<36 ∧ (((6*a.val+b.val)/6:ℕ):Digit)=a ∧ (((6*a.val+b.val)%6:ℕ):Digit)=b:=by decide +kernel
  obtain ⟨bound,first,second⟩:=ab a b
  have mr : massOf r=17-(mass a+mass b):=by simp [massOf] at sum ⊢;omega
  have er : feeOf r≤2-(fee a+fee b):=by simp [feeOf] at cap ⊢;omega
  have lr : r.length=7:=by simp at len;omega
  have hit:=suffix_mem r _ er
  rw [mr,lr] at hit
  refine ⟨by rw [hd];exact bound,?_⟩
  simp only [hd,candidates,first,second]
  exact List.mem_map.mpr ⟨r,hit,rfl⟩

def mounted (ds : Digits) : Bool :=
  let b:=canonical ds
  decide (Fits (word ds) (word b) (gauge ds)) &&
    decide (b.length=9 ∧ massOf b=17 ∧ feeOf b≤2) && decide (canonical b=b)

set_option maxRecDepth 100000 in
theorem every_mount : ∀ h : Fin 36,(candidates h.val).all mounted=true := by native_decide

theorem normalization (ds : Digits) (len : ds.length=9) (sum : massOf ds=17) (cap : feeOf ds≤2) :
    Fits (word ds) (word (canonical ds)) (gauge ds) ∧
      (special (canonical ds)=true ∨
        ∃ h : Fin 36,canonical ds∈charged h.val) := by
  obtain ⟨bound,member⟩:=candidates_mem ds len sum cap
  have h:=List.all_eq_true.mp (every_mount ⟨_,bound⟩) ds member
  have h2 : mounted ds = true := h
  unfold mounted at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨matchOK,sz,total,feeBound⟩,ident⟩:=h2
  refine ⟨matchOK,?_⟩
  obtain ⟨hb,bc⟩:=candidates_mem (canonical ds) sz total feeBound
  cases e:special (canonical ds)
  · right;refine ⟨⟨_,hb⟩,List.mem_filter.mpr ⟨bc,?_⟩⟩
    simp [e,ident]
  · exact Or.inl rfl
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords
