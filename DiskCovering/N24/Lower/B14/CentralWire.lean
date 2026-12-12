module

public import DiskCovering.N24.Lower.B14.CentralRelabel
public import DiskCovering.N24.Lower.B14.SupplementalPrices

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralWire
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.NamedPins

abbrev Triple := Fin 24 × Fin 24 × Fin 24

def sorted (a b c : Fin 24) : Triple :=
  if a≤b then (if b≤c then (a,b,c) else if a≤c then (a,c,b) else (c,a,b))
  else (if a≤c then (b,a,c) else if b≤c then (b,c,a) else (c,b,a))

theorem sorted_set {V : Type*} [DecidableEq V] (f : Fin 24→V) (a b c : Fin 24) :
    {f (sorted a b c).1,f (sorted a b c).2.1,f (sorted a b c).2.2}=
      ({f a,f b,f c} : Finset V) := by
  unfold sorted
  split_ifs <;> ext x <;> simp [or_comm,or_left_comm]

theorem sorted_code (a b c : Fin 24) :
    tripleCode (sorted a b c).1 (sorted a b c).2.1 (sorted a b c).2.2 =
      DiskCovering.N24.Lower.B14.AnnularPacket.code a.val b.val c.val := by
  unfold sorted
  split_ifs <;> simp only [Fin.le_def] at * <;>
    dsimp only [tripleCode,DiskCovering.N24.Lower.B14.AnnularPacket.code] <;> omega

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

theorem on_face (P : Placement D C) (L : Labels D C P.O P.S) (a b c : Fin 24)
    (occurs : DiskCovering.N24.Lower.B14.AnnularPacket.code a.val b.val c.val∈source D C L) : original D C L a b c := by
  obtain ⟨u,v,w,f,_,_,num,F⟩ := source_is_original D C L occurs
  obtain ⟨p,q,r⟩ := tripleCode_inj ((sorted_code a b c).trans num)
  exact ⟨f,F.trans (by rw [←p,←q,←r,sorted_set])⟩

structure Move where
  rev : Bool
  slots : Array ℕ
  deriving Inhabited

def Move.name (m : Move) (v : Fin 24) : Fin 24 :=
  ⟨((m.slots[v.val]?).getD 24)%24,Nat.mod_lt _ (by decide)⟩
def Move.owner (m : Move) (i : Fin 14) : Fin 14 :=
  ⟨(m.name (ownerId i)).val%14,Nat.mod_lt _ (by decide)⟩
def Move.shell (m : Move) {n : ℕ} (hn : n≤10) (i : Fin n) : Fin n :=
  ⟨((m.name (DiskCovering.N24.Lower.B14.CentralRelabel.shellLabel hn i)).val-14)%n,Nat.mod_lt _
    (by have := i.isLt; omega)⟩

def checkPerm {n : ℕ} (f : Fin n→Fin n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (f i=f j → i=j)
theorem injective {n : ℕ} {f : Fin n→Fin n} (h : checkPerm f=true) : Function.Injective f := by
  intro i j
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange _)) j (List.mem_finRange _))

def chain {n : ℕ} (r : Bool) (f : Fin n→Fin n) := (List.finRange n).all fun i =>
  decide (if r then finRotate n (f (finRotate n i))=f i else finRotate n (f i)=f (finRotate n i))

def Move.check (m : Move) (n : ℕ) : Bool := if hn : n≤10 then
  (((checkPerm m.name && checkPerm m.owner) && checkPerm (m.shell hn)) &&
    (chain m.rev m.owner && chain m.rev (m.shell hn))) &&
    (((List.finRange 14).all fun i => decide (m.name (ownerId i)=ownerId (m.owner i))) &&
    ((List.finRange n).all fun i => decide (m.name (DiskCovering.N24.Lower.B14.CentralRelabel.shellLabel hn i)=DiskCovering.N24.Lower.B14.CentralRelabel.shellLabel hn (m.shell hn i))) &&
    (List.finRange 24).all fun i => decide (14 + n ≤ (m.name i).val ↔ 14 + n ≤ i.val))
  else false

noncomputable def Move.action (m : Move) {n : ℕ} (hn : n≤10) (valid : m.check n=true) :
    DiskCovering.N24.Lower.B14.CentralRelabel.Action n hn := by
  simp only [Move.check,dite_eq_left hn,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨perm,own⟩,shellPerm⟩,ho,hs⟩,⟨o,s⟩,deep⟩ := valid
  let equiv {k : ℕ} (f : Fin k→Fin k) (ok : checkPerm f=true) :=
    Equiv.ofBijective f ⟨injective ok,Finite.injective_iff_surjective.mp (injective ok)⟩
  exact ⟨m.rev,equiv m.owner own,equiv (m.shell hn) shellPerm,equiv m.name perm,
    fun i => of_decide_eq_true (List.all_eq_true.mp ho i (List.mem_finRange _)),
    fun i => of_decide_eq_true (List.all_eq_true.mp hs i (List.mem_finRange _)),
    fun i => of_decide_eq_true (List.all_eq_true.mp o i (List.mem_finRange _)),
    fun i => of_decide_eq_true (List.all_eq_true.mp s i (List.mem_finRange _)),
    fun i => of_decide_eq_true (List.all_eq_true.mp deep i (List.mem_finRange _))⟩

def placedKey (m : Move) (k : Key) := DiskCovering.N24.Lower.B14.AnnularPacket.code (m.name k.a).val (m.name k.b).val (m.name k.c).val

def innerCheck (m : Move) (faces : List ℕ) (row : DiskCovering.N24.Lower.B14.StressPacket.Row) :=
  (row.groups.filterMap (groupKey row)).all fun k =>
    decide (k.a<k.b ∧ k.b<k.c) && faces.contains (placedKey m k)

theorem inner (P : Placement D C) (L : Labels D C P.O P.S) (m : Move) (valid : m.check C.rim.size=true)
    (i : Fin 677) (hk : (DiskCovering.N24.Lower.B14.InnerTerminal.row i).word.length=C.rim.size)
    (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0) (hr : D.rho≤comparisonRadius)
    (fs : List ℕ) (physical : ∀ x∈fs,x∈source D C L) (test : innerCheck m fs (DiskCovering.N24.Lower.B14.InnerTerminal.row i)=true) :
    False := by
  have small : C.rim.size≤10 := by have := C.upper; omega
  apply DiskCovering.N24.Lower.B14.CentralRelabel.inner (m.action small valid) P L i hk hb hm ha hr
  intro g hg k found
  have occurs := List.mem_filterMap.mpr ⟨g,hg,found⟩
  obtain ⟨sorted,whereAt⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test k occurs)
  obtain ⟨ab,bc⟩ := of_decide_eq_true sorted
  refine ⟨ab,bc,on_face P L _ _ _ (physical _ ?_)⟩
  change placedKey m k ∈ fs
  exact List.contains_iff_mem.mp whereAt

end DiskCovering.N24.Lower.B14.CentralWire
