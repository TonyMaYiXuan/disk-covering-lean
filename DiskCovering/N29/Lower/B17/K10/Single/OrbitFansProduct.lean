module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitValence
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleWalk

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.Exact.Interval DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct Fan.B17Unit22.FanSample
open scoped BigOperators Classical

def aggregate (L:List Bool):Matrix 63:=
  match L with
  | []=>portFare
  | b::bs=>accumulate (pricedEdge b) (bs.map pricedEdge)
def quoteCore (seams:Bool) (L:List Bool):Matrix 63:=
  let A:=aggregate L
  let B:=if seams then Role.shortPath A L else A
  Vector.ofFn fun i=>Vector.ofFn fun j=>
    let p:=max (value A i j) (value portFare i j)
    if seams then max p (value B i j) else p

/-- The nine clipped SOO fans up to length three, with their genuine jump at each admissible position. -/
def pattern:Fin 9→List Bool:=![[false],[true],[false,false],[true,false],[false,true],
   [false,false,false],[true,false,false],[false,true,false],[false,false,true]]
def patternId:List Bool→Option (Fin 9)
  | [false]=>some 0
  | [true]=>some 1
  | [false,false]=>some 2
  | [true,false]=>some 3
  | [false,true]=>some 4
  | [false,false,false]=>some 5
  | [true,false,false]=>some 6
  | [false,true,false]=>some 7
  | [false,false,true]=>some 8
  | _=>none
def withSeams:Vector (Matrix 63) 9:=Vector.ofFn fun k=>quoteCore true (pattern k)
def withoutSeams:Vector (Matrix 63) 9:=Vector.ofFn fun k=>quoteCore false (pattern k)
def cached (seams:Bool) (i:Fin 9):Matrix 63:=if seams then withSeams.get i else withoutSeams.get i
theorem cached_eq (seams:Bool) (i:Fin 9):cached seams i=quoteCore seams (pattern i):=by
  cases seams
  · change (Vector.ofFn fun k => quoteCore false (pattern k))[i.val] = _
    exact Vector.getElem_ofFn i.isLt
  · change (Vector.ofFn fun k => quoteCore true (pattern k))[i.val] = _
    exact Vector.getElem_ofFn i.isLt
def quoteFor (seams:Bool) (L:List Bool):Matrix 63:=
  match patternId L with
  | some i=>if pattern i=L then cached seams i else quoteCore seams L
  | none=>quoteCore seams L
theorem quote_eq (seams:Bool) (L:List Bool):quoteFor seams L=quoteCore seams L:=by
  unfold quoteFor
  cases eq:patternId L with
  | none=>rfl
  | some k=>by_cases h:pattern k=L <;> simp [h,cached_eq]
def flags (w:List ℤ) (j:Shell):=(costAt w j).map (fun i=>decide (i=0))
def lapFor (seams:Bool) (w:List ℤ):ℤ:=
  match groups w with
  | []=>0
  | j::js=>lower (quoteFor seams (flags w j)) (js.map (fun k=>quoteFor seams (flags w k)))
private theorem map_link {α:Type*} (f:Owner→Bin) (xs:List α) (a z:Owner) (l r:α→Owner)
    (edge:α→Edge 63) (left:∀j,(edge j).left=f (l j)) (right:∀ j,(edge j).right=f (r j))
    (matchAt:List α→Owner→Prop)
    (nil:∀ a,matchAt [] a→a=z)
    (cons:∀ j L a,matchAt (j::L) a→l j=a ∧ matchAt L (r j))
    (yes:matchAt xs a):Fan.B17Unit22.FanProduct.linked (f a) (xs.map edge) (f z):=by
  induction xs generalizing a with
  | nil=>exact congrArg f (nil a yes)
  | cons j js ih=>
    obtain ⟨eq,rest⟩:=cons j js a yes
    exact ⟨(left j).trans (congrArg f eq),(right j).symm ▸ ih (r j) rest⟩

theorem scaled_sum {α:Type*} (k:ℝ) (L:List α) (f:α→ℝ): (L.map (fun v=>k*f v)).sum=k*(L.map f).sum:=by
  induction L with
  | nil=>simp
  | cons a as ih=>simp [ih,mul_add]

private theorem keep_book (xs:List Owner) (a z:Owner) (ch:chain a xs z=true) (G:Owner→ℝ)
    (q:Owner→Nat) (non:xs≠[]) (fees:Owner→ℝ) (row:∀i∈xs,fees i=G (next i)-G i ∧
      (unit:ℝ)*|G i|≤(q i:ℝ) ∧ (unit:ℝ)*|G (next i)|≤(q (next i):ℝ)):
    (xs.map fees).sum=G z-G a ∧ (unit:ℝ)*|G a|≤(q a:ℝ) ∧ (unit:ℝ)*|G z|≤(q z:ℝ):=by
  refine ⟨chain_sum G fees a z xs ch (fun i m=>(row i m).1),?_⟩
  cases xs with
  | nil=>contradiction
  | cons i is=>
    obtain ⟨eq,more⟩:=Bool.and_eq_true_iff.mp ch
    have same:i=a:=of_decide_eq_true eq
    have left:=same ▸ (row i (by simp)).2.1
    refine ⟨left,?_⟩
    have tail (L:List Owner) (p:Owner) (valid:chain p L z=true) (init:(unit:ℝ)*|G p|≤(q p:ℝ))
        (last:∀ k∈L,(unit:ℝ)*|G (next k)|≤(q (next k):ℝ)):(unit:ℝ)*|G z|≤(q z:ℝ):=by
      induction L generalizing p with
      | nil=>exact (of_decide_eq_true valid : p=z) ▸ init
      | cons j js ih=>exact ih (next j) (Bool.and_eq_true_iff.mp valid).2 (last j (by simp))
                        (fun k km=>last k (List.mem_cons_of_mem _ km))
    exact tail is (next i) more (row i (by simp)).2.2 (fun k km=>(row k (List.mem_cons_of_mem _ km)).2.2)

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

private theorem value_ofFn (f : Bin→Bin→ℤ) (i j : Bin) :
    value (Vector.ofFn fun a => Vector.ofFn fun b => f a b) i j = f i j := by
  change ((Vector.ofFn fun a => Vector.ofFn fun b => f a b)[i.val])[j.val] = _
  simp only [Vector.getElem_ofFn]

private theorem priced_value (b : Bool) (i j : Bin) :
    value (pricedEdge b) i j = edgePrice b i j :=
  value_ofFn (edgePrice b) i j

theorem quote_value (seams : Bool) (L : List Bool) (i j : Bin) :
    value (quoteCore seams L) i j =
      let A := aggregate L
      let p := max (value A i j) (endpoint i j)
      if seams then max p (value (Role.shortPath A L) i j) else p := by
  unfold quoteCore portFare
  rw [value_ofFn,value_ofFn]
  cases seams <;> rfl

attribute [local irreducible] edgePrice in
theorem fanFor (seams:Bool) (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    (x:Owner→Bin) (fits:∀i,Contains (Port.owner (x i)) (realRadius D hb i))
    (j:Shell) (non:costAt (word E) j≠[]) (layout:tile (word E) j=true):
    let L:=costAt (word E) j;let X:=fun i:Owner=>x (E.origin+i)
    (value (quoteFor seams (flags (word E) j)) (X (first (word E) j)) (X (last (word E) j)):ℝ)≤
        (unit:ℝ)*(L.map (originalFee C E T)).sum:=by
  let w:=word E;let L:=costAt w j;let X:=fun i:Owner=>x (E.origin+i)
  let z:=C.patch.vertices (finCongr C.size.symm (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.cell C.cumulative (E.marked+j)))
  let a:=first w j;let b:=last w j;let fee:=originalFee C E T
  obtain ⟨ch,occ⟩:=Bool.and_eq_true_iff.mp layout
  have membership (i:Owner) (m:i∈L):E.origin+i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) ∧ C.ears.w (E.origin+i)=z:=
    same_shell E j i (of_decide_eq_true (List.all_eq_true.mp occ i m))
  obtain ⟨i₀,m₀⟩:=List.exists_mem_of_ne_nil _ non
  obtain ⟨G,s,ports⟩:=original_shell C.toTour.toChart M coarse cap T pos x fits z
    ⟨E.origin+i₀,(membership i₀ m₀).1,(membership i₀ m₀).2⟩
  let P:=fun i:Owner=>G (E.origin+i)
  let q:=fun i:Owner=>Port.recorded s (X i) >>> 35
  have row (i:Owner) (im:i∈L):fee i=P (next i)-P i ∧ (unit:ℝ)*|P i|≤(q i:ℝ) ∧ (unit:ℝ)*|P (next i)|≤(q (next i):ℝ):=by
    have qx:=ports _ (membership i im).1 (membership i im).2
    simpa only [fee,originalFee,P,q,X,(transport E i).2.1] using qx
  obtain ⟨difference,firstBound,lastBound⟩:=keep_book L a b ch P q non fee row
  have top:endpoint (X a) (X b)≤-((q a:ℤ)+(q b:ℤ)):=meet_le _ s
  have pc:(endpoint (X a) (X b):ℝ)≤(unit:ℝ)*(L.map fee).sum:=by
    have ar:(endpoint (X a) (X b):ℝ)≤-((q a:ℝ)+(q b:ℝ)):=by exact_mod_cast top
    rw [difference]
    have u:(0:ℝ)≤unit:=by norm_num [unit]
    linarith only [ar,firstBound,lastBound,mul_le_mul_of_nonneg_left (le_abs_self (P a)) u,mul_le_mul_of_nonneg_left (neg_le_abs (P b)) u]
  let edge:Owner→Edge 63:=fun i=>⟨X i,X (next i),pricedEdge (decide (i=0)),(unit:ℝ)*fee i⟩
  have edgePay (i:Owner) (im:i∈L):
      (value (edge i).price (edge i).left (edge i).right:ℝ)≤(edge i).charge:=by
    have pay:=actual_edge M coarse cap C.ears T pos x fits (E.origin+i) (membership i im).1
    simpa only [edge,priced_value,X,fee,originalFee,(transport E i).2.1,(transport E i).2.2] using pay
  have linkedAt (i:Owner) (L':List Owner) (yes:chain i L' b=true):
      Fan.B17Unit22.FanProduct.linked (X i) (L'.map edge) (X b):=map_link X L' i b id next edge (fun _=>rfl) (fun _=>rfl)
        (fun vs k=>chain k vs b=true) (fun _ h=>of_decide_eq_true h)
        (fun _ _ _ h=>⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩) yes
  have regular:(value (aggregate (flags w j)) (X a) (X b):ℝ)≤(unit:ℝ)*(L.map fee).sum:=by
    change (value (aggregate (L.map (fun i=>decide (i=0)))) (X a) (X b):ℝ)≤_
    change chain a L b = true at ch
    cases eq:L with
    | nil=>exact (non eq).elim
    | cons i is=>
      have stepChain : chain a (i::is) b = true := by
        rw [←eq]
        exact ch
      have entry := Bool.and_eq_true_iff.mp stepChain
      have same:i=a:=of_decide_eq_true entry.1
      have bound:=Fan.B17Unit22.FanProduct.path_lower (edge i) (is.map edge) (X b) (by
        intro v vm
        rw [←List.map_cons] at vm;obtain ⟨k,km,rfl⟩:=List.mem_map.mp vm
        exact edgePay k (eq.symm ▸ km)) (linkedAt (next i) is entry.2)
      simpa only [eq,←same,aggregate,edge,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,
        scaled_sum,mul_add] using bound
  have role:=Role.bounded C E M coarse cap T pos x fits L a b z ch membership (aggregate (flags w j)) regular
  change (value (quoteFor seams (flags w j)) (X a) (X b):ℝ)≤_
  rw [quote_eq,quote_value]
  cases seams
  · simp only [Bool.false_eq_true,ite_false,Int.cast_max]
    exact max_le regular pc
  · simp only [ite_true,Int.cast_max]
    exact max_le (max_le regular pc) role

private theorem joined_total {α β:Type*} (L:List α) (children:α→List β) (f:β→ℝ):
    (L.map (fun j=>((children j).map f).sum)).sum=((L.flatMap children).map f).sum:=by
  induction L with
  | nil=>simp
  | cons x xs ih=>simp [ih]

/-- An original word can use each shell endpoint only with the same radial
index that it uses in the next nonempty shell. -/
theorem certified_lap_for (seams:Bool) (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels)
    (pos:∀f,0<tripleArea d (T.val f)) (ok:book (word E)=true):
    (lapFor seams (word E):ℝ)≤(unit:ℝ)*(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),net C.ears T i):=by
  let w:=word E;let fs:=groups w;let fee:=originalFee C E T
  obtain ⟨x,fit⟩:=placement (D:=D) (hb:=hb) M coarse cap
  let X:=fun i:Owner=>x (E.origin+i)
  let segment:=fun j:Shell=>((costAt w j).map fee).sum
  let steps:Shell→Edge 63:=fun j=>⟨X (first w j),X (last w j),quoteFor seams (flags w j),(unit:ℝ)*segment j⟩
  obtain ⟨checked,closed⟩:=Bool.and_eq_true_iff.mp ok
  have every:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1
  have paid (j:Shell) (mem:j∈fs):(value (steps j).price (steps j).left (steps j).right:ℝ)≤(steps j).charge:=by
    have non:(costAt w j)≠[]:=by
      have u:=(List.mem_filter.mp mem).2
      intro no;simp [no] at u
    exact fanFor seams C E M coarse cap T pos x fit j non (every j mem)
  have trueSum:(fs.map (fun j=>(steps j).charge)).sum=(unit:ℝ)*(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),net C.ears T i):=by
    change (fs.map (fun j=>(unit:ℝ)*(((costAt w j).map fee).sum))).sum=_
    rw [scaled_sum,joined_total,total E T ok]
  cases eq:fs with
  | nil =>
    have keys : groups (word E) = [] := eq
    rw [keys] at closed
    contradiction
  | cons j js=>
    have keys : groups (word E) = j :: js := eq
    have loop:linked w (last w j) js (first w j)=true := by
      rw [keys] at closed
      exact closed
    have join:Fan.B17Unit22.FanProduct.linked (steps j).right (js.map steps) (steps j).left:=
      map_link X js (last w j) (first w j) (first w) (last w) steps (fun _=>rfl) (fun _=>rfl)
        (fun vs k=>linked w k vs (first w j)=true) (fun _ h=>of_decide_eq_true h)
        (fun _ _ _ h=>⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩) loop
    have path:=closed_lower (steps j) (js.map steps) (by
      intro v vm;rw [←List.map_cons] at vm;obtain ⟨k,km,rfl⟩:=List.mem_map.mp vm
      exact paid k (eq.symm ▸ km)) join
    rw [←trueSum]
    unfold lapFor
    rw [keys,eq]
    simpa only [steps,w,List.map_map,Function.comp_def,List.map_cons] using path

def blockedFor (seams:Bool) (key:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (w:List ℤ):Bool:=
  match DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.find key with
  | none=>false
  | some t=>book w && decide (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.roof t<2*(971/100:ℚ)*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo+(lapFor seams w:ℚ)/unit)

theorem survivesFor (seams:Bool) (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):
    blockedFor seams C.key (word E)=false:=by
  apply Bool.eq_false_iff.mpr;intro certificate
  obtain ⟨T,positive⟩:=D.incidences.recurs.original_orientation M
  obtain ⟨t,found,bill⟩:=if seams then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Valence.outer_limit C M A C.patch hn coarse cap T positive lo hi
    else actual_limit C M A C.patch hn coarse cap inner T positive lo hi
  simp only [blockedFor,found] at certificate
  obtain ⟨good,strict⟩:=Bool.and_eq_true_iff.mp certificate
  have exactBound:=certified_lap_for seams C E M coarse cap T positive good
  have cost:(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.roof t:ℝ)<2*(971/100:ℝ)*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo:ℝ)+(lapFor seams (word E):ℝ)/(unit:ℝ):=by
    have h : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.roof t < 2*(971/100:ℚ)*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo+(lapFor seams (word E):ℚ)/unit :=
      of_decide_eq_true strict
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_natCast]
      using (Rat.cast_lt (K := ℝ)).mpr h
  have lower:=DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.1
  have upper:=bill C.ears
  norm_num [unit] at exactBound cost
  linarith only [cost,exactBound,lower,upper]

abbrev quote:=quoteFor true
abbrev lap:=lapFor true
abbrev blocked:=blockedFor true
theorem survives (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):
    blocked C.key (word E)=false:=survivesFor true C E M A hn coarse cap inner lo hi

namespace Baseline
abbrev quote:=quoteFor false
abbrev lap:=lapFor false
abbrev blocked:=blockedFor false
theorem survives (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):
    blocked C.key (word E)=false:=survivesFor false C E M A hn coarse cap inner lo hi
end Baseline
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
