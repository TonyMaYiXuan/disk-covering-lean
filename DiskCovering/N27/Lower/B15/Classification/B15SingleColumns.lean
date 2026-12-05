module

public import DiskCovering.N27.Lower.B15.Classification.B15OneDeepCoverage
public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.Exact.Certificate.TwoDeepGraph

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleColumns

open DiskCovering.Exact B15OneDeepFinite B15HighAnnulus B15OneDeepOuter OneDeepGraph

structure Table where
  full : Nat
  low : Nat
  offsets : Array Nat
  packed : Array Nat
  columns : Array Nat
  deriving DecidableEq, Repr

def edge (t : Table) {k : Nat} (a b : Fin (k+1)) : Nat :=
  t.columns[12*a.val+b.val]?.getD 0

def encodedBit {k : Nat} (G : Graph k) (j : Fin 144) : Bool :=
  if ha : j.val/12<k+1 then
    if hb : j.val%12<k+1 then decide ((⟨j.val/12,ha⟩,⟨j.val%12,hb⟩)∈G) else false
  else false

def code {k : Nat} (G : Graph k) : Nat := TwoDeepGraph.maskValue (encodedBit G)

theorem code_bit {k : Nat} (hk : k≤11) (G : Graph k) (a b : Fin (k+1)) :
    (code G).testBit (12*a.val+b.val)=decide ((a,b)∈G) := by
  let j : Fin 144 := ⟨12*a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩
  have ha : j.val/12=a.val := by dsimp [j]; have := b.isLt; omega
  have hb : j.val%12=b.val := by dsimp [j]; have := b.isLt; omega
  change (code G).testBit j.val=_
  rw [code,TwoDeepGraph.maskValue_testBit]
  simp only [encodedBit,ha,hb,dite_eq_left a.isLt,dite_eq_left b.isLt]

def degree (k c : Nat) : Nat :=
  (Finset.univ.filter (fun a : Fin k => c.testBit (12*a.val+k))).card

theorem degree_code {k : Nat} (hk : k≤11) (G : Graph k) : degree k (code G)=(neighbors G).card := by
  unfold degree neighbors
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [show (code G).testBit (12*a.val+k)=decide ((OneDeepCentralGenerator.shellLabel a,
      OneDeepCentralGenerator.deepLabel k)∈G) from
    code_bit hk G (OneDeepCentralGenerator.shellLabel a) (OneDeepCentralGenerator.deepLabel k)]
  simp

def binds (t : Table) (k c i : Nat) : Bool :=
  (t.full.testBit i && decide (t.low.testBit i=decide (degree k c<9))) &&
    (List.finRange 144).all (fun p => decide ((t.columns[p.val]?.getD 0).testBit i=c.testBit p.val))

def bucket {k : Nat} (hk : k≤12) (N : Finset (Fin k)) : List Nat :=
  ((OneDeepCentralGenerator.choices hk N).image (fun X => code (ofComplex X))).sort (· ≤ ·)

def keyAt (t : Table) (i : Nat) : Nat :=
  ((t.packed[i/24]?.getD 0) >>> (144*(i%24))) % 2^144

def bucketCheck {k : Nat} (hk : k≤12) (t : Table) (size : Nat) (s : Fin (2^k)) : Bool :=
  let N := FiniteBitset.members k s.val
  if N.card<4 then true else
    let start := t.offsets[s.val]?.getD 0
    (bucket hk N).zipIdx.all (fun e => decide (start+e.2<size ∧ keyAt t (start+e.2)=e.1))

theorem represented {k size : Nat} {hk : k≤12} (t : Table)
    (binding : ∀ s,bucketCheck hk t size s=true)
    (checked : ∀ i : Fin size,binds t k (keyAt t i.val) i.val=true) {G : Graph k} (hG : G∈family k hk) :
    ∃ i,binds t k (code G) i=true := by
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hG
  obtain ⟨N,hN,hX⟩ := Finset.mem_biUnion.mp hX
  have degreeN : 4≤N.card := (Finset.mem_filter.mp hN).2
  let s : Fin (2^k) := ⟨TwoDeepGraph.maskValue (fun i : Fin k => decide (i∈N)),
    TwoDeepGraph.maskValue_lt _⟩
  have eqN : FiniteBitset.members k s.val=N := by
    ext i
    simp only [FiniteBitset.mem_members,FiniteBitset.mem,s,TwoDeepGraph.maskValue_testBit,decide_eq_true_eq]
  have member : code (ofComplex X)∈(OneDeepCentralGenerator.choices hk N).image (fun T => code (ofComplex T)) :=
    Finset.mem_image.mpr ⟨X,hX,rfl⟩
  have m : code (ofComplex X)∈bucket hk N := by simpa only [bucket,Finset.mem_sort] using member
  obtain ⟨j,hj,hit⟩ := List.mem_iff_getElem.mp m
  have gate := binding s
  simp only [bucketCheck,eqN,ite_eq_right (Nat.not_lt.mpr degreeN)] at gate
  have hm : (code (ofComplex X),j)∈(bucket hk N).zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem hj,hit]
  have pos := of_decide_eq_true (List.all_eq_true.mp gate _ hm)
  let i : Fin size := ⟨(t.offsets[s.val]?.getD 0)+j,pos.1⟩
  have memberKey : keyAt t i.val=code (ofComplex X) := pos.2
  exact ⟨i.val,by simpa only [memberKey] using checked i⟩

@[irreducible] def outerTable (F : Finset (Finset Nat)) : Array (Finset Nat) :=
  Array.ofFn (fun a : Fin 27 => F.biUnion fun f => if a.val∈f then f else ∅)

def neighborsOf (A : Array (Finset Nat)) (a : Fin 27) := A[a.val]?.getD ∅

theorem outer_mem_nat (F : Finset (Finset Nat)) (a : Fin 27) (b : Nat) :
    b∈neighborsOf (outerTable F) a ↔ ∃ f∈F,a.val∈f ∧ b∈f := by
  have eqn : neighborsOf (outerTable F) a=F.biUnion (fun f => if a.val∈f then f else ∅) := by
    simp [neighborsOf,outerTable,a.isLt]
  rw [eqn,Finset.mem_biUnion]
  constructor
  · rintro ⟨f,hf,hb⟩
    by_cases ha : a.val∈f
    · exact ⟨f,hf,ha,by simpa [ha] using hb⟩
    · simp [ha] at hb
  · rintro ⟨f,hf,ha,hb⟩
    exact ⟨f,hf,by simpa [ha] using hb⟩

theorem outer_mem (F : Finset (Finset Nat)) (a b : Fin 27) :
    b.val∈neighborsOf (outerTable F) a ↔ ∃ f∈F,a.val∈f ∧ b.val∈f :=
  outer_mem_nat F a b.val

def physical {k : Nat} (v : Fin 27) : Option (Fin (k+1)) :=
  if v.val=26 then some ⟨k,by omega⟩
  else if h : 15≤v.val ∧ v.val<15+k then some ⟨v.val-15,by omega⟩ else none

theorem physical_sound {k : Nat} (hk : k≤11) (v : Fin 27) (a : Fin (k+1))
    (h : physical v=some a) : centralLabel hk a=v := by
  by_cases hd : v.val=26
  · simp only [physical,ite_eq_left hd,Option.some.injEq] at h
    subst a
    apply Fin.ext
    simp [centralLabel,hd]
  · by_cases hs : 15≤v.val ∧ v.val<15+k
    · simp only [physical,ite_eq_right hd,dite_eq_left hs,Option.some.injEq] at h
      subst a
      have lt : v.val-15<k := by omega
      apply Fin.ext
      simp only [centralLabel,dite_eq_left lt]
      omega
    · simp [physical,hd,hs] at h

def payEdge (t : Table) {k : Nat} (A : Array (Finset Nat)) (p : Pair) : Nat :=
  if p.1=p.2 then 0 else if p.2.val∈neighborsOf A p.1 then t.full else
    match physical (k:=k) p.1, physical (k:=k) p.2 with
    | some a,some b => edge t a b ||| edge t b a
    | _,_ => 0

theorem column_bit {k i : Nat} (hk : k≤11) (t : Table) (G : Graph k)
    (h : binds t k (code G) i=true) (a b : Fin (k+1)) :
    (edge t a b).testBit i=decide ((a,b)∈G) := by
  let j : Fin 144 := ⟨12*a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩
  have z := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j (List.mem_finRange j))
  exact z.trans (code_bit hk G a b)

theorem payEdge_sound {k i : Nat} (hk : k≤11) (t : Table) (G : Graph k)
    (h : binds t k (code G) i=true) (F : Finset (Finset Nat)) (p : Pair)
    (pay : (payEdge (k:=k) t (outerTable F) p).testBit i=true) : graph hk F G p.1 p.2=true := by
  unfold graph
  by_cases eqp : p.1=p.2
  · simp [payEdge,eqp] at pay
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true eqp,?_⟩
    by_cases f : p.2.val∈neighborsOf (outerTable F) p.1
    · have hex : ∃ face ∈ F, p.1.val ∈ face ∧ p.2.val ∈ face :=
        (outer_mem F p.1 p.2).mp f
      obtain ⟨face,mem,ha,hb⟩ := hex
      exact Bool.or_eq_true_iff.mpr (Or.inl ((Finset.checkAny_eq_true _ _).mpr
        ⟨face,mem,decide_eq_true ⟨ha,hb⟩⟩))
    · apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply (Finset.checkAny_eq_true _ _).mpr
      cases h1 : physical (k:=k) p.1 with
      | none => simp [payEdge,eqp,f,h1] at pay
      | some a =>
        cases h2 : physical (k:=k) p.2 with
        | none => simp [payEdge,eqp,f,h1,h2] at pay
        | some b =>
          simp only [payEdge,ite_eq_right eqp,ite_eq_right f,h1,h2,Nat.testBit_or,Bool.or_eq_true] at pay
          have u := physical_sound hk _ _ h1
          have v := physical_sound hk _ _ h2
          rcases pay with ab|ba
          · exact ⟨(a,b),of_decide_eq_true ((column_bit hk t G h a b).symm.trans ab),
              decide_eq_true (Or.inl ⟨u,v⟩)⟩
          · exact ⟨(b,a),of_decide_eq_true ((column_bit hk t G h b a).symm.trans ba),
              decide_eq_true (Or.inr ⟨v,u⟩)⟩

end DiskCovering.N27.Classification.B15SingleColumns
