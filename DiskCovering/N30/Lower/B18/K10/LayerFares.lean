module

public import DiskCovering.N30.Lower.B18.K10.FareCache
public import DiskCovering.N30.Lower.B18.K10.FastMesh
public import DiskCovering.N30.Lower.B18.K10.Empty.Banks
public import DiskCovering.N30.Lower.B18.K10.Marked.Moved
meta import DiskCovering.N30.Lower.B18.K10.FastMesh

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerFares
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Grades.B18Actual.TenGradeExit B17.FullStars.FullStarRates
open scoped Classical BigOperators

/-- On a fixed physical chart all receiver tariffs can share the exact same
triangle evaluations, including zeros and the marked three-owner face. -/
def caps (S : Finset Tile) (q : Interior→Price) (r : Rate) (field : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.Field) (b : Book) :=
  let F:=retained S
  let recipe:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.recipe r q field F
  let extra:=(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F).foldl (fun memo t=>fill memo (recipe t)) b
  ((∑t∈F,lookup extra (recipe t)),extra)

theorem caps_eq (S : Finset Tile) (q : Interior→Price) (r : Rate) (field : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.Field) (b : Book) :
    (caps S q r field b).1=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q field (retained S):=by
  simp only [caps,DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap,lookup_eq]

def marked (C : Finset Tile) (w : Word) (e : Fin 18) (r : Rate) (ds : Option (Price×Price))
    (o n c : B17.FullStars.FullStarPolygon.Key→ℚ) (t : Bank) (fine : Bool) :
    StateM Book (Computed (Grades.B18Actual.TenGradeExit.one C w e r ds o n c t fine)):=do
  let S:=region C w
  let q:=Stars.B18Actual.TenStarZero.fees r S ds
  let ok:=Stars.B18Actual.TenStarPorts.regular w e && valid S q && (retained S).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped
  if bad:ok=false then return ⟨false,by change false=(ok && _);rw [bad];rfl⟩
  else
    let old←get
    let row:=caps S q r (field S t fine) old
    set row.2
    let payment:=Stars.B18Actual.TenStarOne.expense S w e o n c
    return ⟨decide (row.1+payment<Stars.B18Actual.TenStarZero.required r q),by
      have yes:ok=true:=by cases cond:ok <;> simp_all
      change decide (row.1+payment<Stars.B18Actual.TenStarZero.required r q)=(ok && decide (_+payment<Stars.B18Actual.TenStarZero.required r q))
      rw [yes,show row.1=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S t fine) (retained S) from caps_eq ..];rfl⟩

def empty (C : Finset Tile) (w : Word) (p : Empty.B18Actual.TenEmptyPrices.Profile) :
    StateM Book (Computed (Empty.B18Actual.TenEmptyPrices.check C w p)):=do
  let S:=region C w
  let q:=Empty.B18Actual.TenEmptyPrices.fee w C p
  let f:=Empty.B18Actual.TenEmptyPrices.field w C p
  let ok:=valid S q && S.checkAll (Empty.B18Actual.TenEmptyPay.absent q) && (retained S).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped
  if bad:ok=false then return ⟨false,by change false=(ok && _);rw [bad];rfl⟩
  else
    let old←get
    let row:=caps S q Empty.B18Actual.TenEmptyPay.rate f old
    set row.2
    return ⟨decide (row.1<Empty.B18Actual.TenEmptyPay.bound w q),by
      have yes:ok=true:=by cases cond:ok <;> simp_all
      change decide (row.1<Empty.B18Actual.TenEmptyPay.bound w q)=(ok && decide (_<Empty.B18Actual.TenEmptyPay.bound w q))
      rw [yes,show row.1=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap Empty.B18Actual.TenEmptyPay.rate q f (retained S) from caps_eq ..];rfl⟩

def emptyBank (a b : Nat) (C : Finset Tile) (w : Word) :
    StateM Book (Computed (Empty.B18Actual.TenEmptyBanks.gate a b C w)):=do
  let n:=(Finset.univ.filter (fun i : Fin 10=>w.width i=0)).card
  match h:Empty.B18Actual.TenEmptyBanks.profile a b (min n 2) with
  | none=>return ⟨false,by unfold Empty.B18Actual.TenEmptyBanks.gate;change false=(match Empty.B18Actual.TenEmptyBanks.profile a b (min n 2) with | none=>false | some v=>Empty.B18Actual.TenEmptyPrices.check C w v);rw [h]⟩
  | some p=>
    let result←empty C w p
    return ⟨result.val,by unfold Empty.B18Actual.TenEmptyBanks.gate;change result.val=(match Empty.B18Actual.TenEmptyBanks.profile a b (min n 2) with | none=>false | some v=>Empty.B18Actual.TenEmptyPrices.check C w v);rw [h];exact result.property⟩

def freeAt (l : Stars.B18Actual.TenStarRates.Layer) (C : Finset Tile) (w : Word) :
    StateM Book (Computed (Types.B18Actual.TenTypedFree.check l C w)):=do
  let r:=Stars.B18Actual.TenStarRates.rates l
  let ds:=Types.B18Actual.TenTypedFree.deepFees l
  let o:=Stars.B18Actual.TenStarOrdinaryRates.cost l
  if first:Stars.B18Actual.TenStarZero.fails C w r ds o=true then
    return ⟨true,by change true=((Stars.B18Actual.TenStarZero.fails C w r ds o || _) || _);rw [first];rfl⟩
  else
    let x←DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.zero C w r ds o (Grades.B18Actual.TenGradeBanks.table0 l) false
    if yes:x.val=true then return ⟨true,by
      have b:=x.property.symm.trans yes
      change true=((_ || Grades.B18Actual.TenGradeExit.zero C w r ds o (Grades.B18Actual.TenGradeBanks.table0 l) false) || _)
      rw [b];simp⟩
    else
      let y←DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.zero C w r ds o (Grades.B18Actual.TenGradeBanks.table1 l) true
      return ⟨y.val,by
        have a:Stars.B18Actual.TenStarZero.fails C w r ds o=false:=by cases h:Stars.B18Actual.TenStarZero.fails C w r ds o <;> simp_all
        have b:Grades.B18Actual.TenGradeExit.zero C w r ds o (Grades.B18Actual.TenGradeBanks.table0 l) false=false:=by
          rw [←x.property];cases h:x.val <;> simp_all
        change y.val=((Stars.B18Actual.TenStarZero.fails C w r ds o || _) || _)
        rw [a,b];exact y.property⟩

def free (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) :
    StateM Book (Computed (Types.B18Actual.TenTypedFree.hit a b C r)):=do
  if empty:r.ear.isNone=true then
    let hitLayer:=fun l=>Stars.B18Actual.TenStarRates.a l==a && Stars.B18Actual.TenStarRates.b l==b && Stars.B18Actual.TenStarRates.ear l==0
    let query:=fun l=>hitLayer l && Types.B18Actual.TenTypedFree.check l C (Fans.B18Actual.FanChart.word r)
    let act : (l:Stars.B18Actual.TenStarRates.Layer)→StateM Book (Computed (query l)):=fun l=>do
      if yes:hitLayer l=true then
        let cost←freeAt l C (Fans.B18Actual.FanChart.word r)
        return ⟨cost.val,by simpa [query,yes] using cost.property⟩
      else return ⟨false,by simp [query,yes]⟩
    let total←any query act (List.finRange 6)
    return ⟨total.val,by simpa [Types.B18Actual.TenTypedFree.hit,empty,query,hitLayer] using total.property⟩
  else return ⟨false,by simp [Types.B18Actual.TenTypedFree.hit,empty]⟩

def moved (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) :
    StateM Book (Computed (Marked.B18Actual.TenMovedMarked.hits a b C r)):=do
  if has:r.ear.isSome=true then
    let w:=Fans.B18Actual.FanChart.word r
    let e:=Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r)
    let applyPrice:=fun (i : Stars.B18Actual.TenStarMarkedRates.Marked) (fine : Bool)=>
      let l:=Stars.B18Actual.TenStarMarkedRates.layer i
      Grades.B18Actual.TenGradeExit.one C w e (Stars.B18Actual.TenStarRates.rates l) (Marked.B18Actual.TenMovedMarked.charges i a b)
        (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Stars.B18Actual.TenStarMarkedRates.adjacent i) (Stars.B18Actual.TenStarMarkedRates.double i) (Grades.B18Actual.TenGradeBanks.bank l fine) fine
    let act:=fun (i : Stars.B18Actual.TenStarMarkedRates.Marked) (fine : Bool)=>
      let l:=Stars.B18Actual.TenStarMarkedRates.layer i
      marked C w e (Stars.B18Actual.TenStarRates.rates l) (Marked.B18Actual.TenMovedMarked.charges i a b)
        (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Stars.B18Actual.TenStarMarkedRates.adjacent i) (Stars.B18Actual.TenStarMarkedRates.double i) (Grades.B18Actual.TenGradeBanks.bank l fine) fine
    let result←any (fun i=>[false,true].any (applyPrice i))
      (fun i=>any (applyPrice i) (act i) [false,true]) (List.finRange 2)
    return ⟨result.val,by simpa [Marked.B18Actual.TenMovedMarked.hits,Marked.B18Actual.TenMovedMarked.applies,has,applyPrice,w,e] using result.property⟩
  else return ⟨false,by simp [Marked.B18Actual.TenMovedMarked.hits,has]⟩

def markedMesh (C : Finset Tile) (w : Word) (m : TenFastMesh.FastMesh) (hm : m = TenFastMesh.buildMesh (region C w))
    (e : Fin 18) (r : Rate) (ds : Option (Price×Price))
    (o n c : B17.FullStars.FullStarPolygon.Key→ℚ) (t : Bank) (fine : Bool) :
    StateM Book (Computed (Grades.B18Actual.TenGradeExit.one C w e r ds o n c t fine)):=do
  let S:=region C w
  if hreg:Stars.B18Actual.TenStarPorts.regular w e=false then
    return ⟨false,by unfold Grades.B18Actual.TenGradeExit.one; dsimp only; rw [hreg]; rfl⟩
  else if hsh:m.shapedOk=false then
    return ⟨false,by
      subst hm
      have hf : (retained S).checkAll TenGrade.shaped = false := by rw [← TenFastMesh.shapedOk_eq]; exact hsh
      unfold Grades.B18Actual.TenGradeExit.one; dsimp only; rw [hf]; simp only [Bool.and_false, Bool.false_and]⟩
  else
    let qt:=TenFastMesh.qTableOfDeg r m.deg ds
    if hv:TenFastMesh.validFast m.deg qt=false then
      return ⟨false,by
        subst hm
        have hqt := TenFastMesh.qTableOfDeg_eq_qTable r S ds
        have hvf : valid S (Stars.B18Actual.TenStarZero.fees r S ds) = false := by
          rw [← TenFastMesh.validFast_eq, ← hqt]; exact hv
        unfold Grades.B18Actual.TenGradeExit.one; dsimp only; rw [hvf]; simp only [Bool.and_false, Bool.false_and]⟩
    else
      let old←get
      let row:=TenFastMesh.quotesMesh m qt r t fine old
      set row.2
      let k := fun j : Fin 10 => Fin.ofNat 10 (m.deg.getD j.val 0 - 4)
      let payment : ℚ := ∑ p : Stars.B18Actual.TenStarPorts.Slot w,
        Stars.B18Actual.TenStarCutBoundary.quote w e (o ∘ k) (n ∘ k) (c ∘ k) p
      return ⟨decide (row.1+payment<TenFastMesh.requiredFast r qt),by
        subst hm
        have hregT : Stars.B18Actual.TenStarPorts.regular w e = true := Bool.eq_true_of_not_eq_false hreg
        have hshT : (TenFastMesh.buildMesh S).shapedOk = true := Bool.eq_true_of_not_eq_false hsh
        have hvT : TenFastMesh.validFast (TenFastMesh.buildMesh S).deg (TenFastMesh.qTableOfDeg r (TenFastMesh.buildMesh S).deg ds) = true :=
          Bool.eq_true_of_not_eq_false hv
        let q := Stars.B18Actual.TenStarZero.fees r S ds
        have hqt : TenFastMesh.qTableOfDeg r (TenFastMesh.degTable S) ds = TenFastMesh.qTable q := TenFastMesh.qTableOfDeg_eq_qTable r S ds
        have hsh_fin : (retained S).checkAll TenGrade.shaped = true := by rw [← TenFastMesh.shapedOk_eq]; exact hshT
        have hvt : valid S q = true := by rw [← TenFastMesh.validFast_eq, ← hqt]; exact hvT
        have hcap : (TenFastMesh.quotesMesh (TenFastMesh.buildMesh S) (TenFastMesh.qTableOfDeg r (TenFastMesh.degTable S) ds) r t fine old).1 =
            TenGrade.cap r q (field S t fine) (retained S) := by rw [hqt]; exact TenFastMesh.quotesMesh_eq hshT q r t fine old
        have hreq : TenFastMesh.requiredFast r (TenFastMesh.qTableOfDeg r (TenFastMesh.degTable S) ds) = Stars.B18Actual.TenStarZero.required r q := by
          rw [hqt]; exact TenFastMesh.requiredFast_eq r q
        have hkfn : (fun j : Fin 10 => Fin.ofNat 10 ((TenFastMesh.degTable S).getD j.val 0 - 4)) =
            (fun j : Fin 10 => Stars.B18Actual.TenStarZero.key S (.inl j)) := by
          funext j; have hd : (TenFastMesh.degTable S).getD j.val 0 = degree S (.inl j) := TenFastMesh.degOf_eq S (.inl j); rw [hd]; rfl
        have hmdeg : (TenFastMesh.buildMesh S).deg = TenFastMesh.degTable S := rfl
        change decide ((TenFastMesh.quotesMesh (TenFastMesh.buildMesh S) (TenFastMesh.qTableOfDeg r (TenFastMesh.buildMesh S).deg ds) r t fine old).1 +
          (∑ p, Stars.B18Actual.TenStarCutBoundary.quote w e (o ∘ fun j => Fin.ofNat 10 ((TenFastMesh.buildMesh S).deg.getD j.val 0 - 4))
            (n ∘ fun j => Fin.ofNat 10 ((TenFastMesh.buildMesh S).deg.getD j.val 0 - 4))
            (c ∘ fun j => Fin.ofNat 10 ((TenFastMesh.buildMesh S).deg.getD j.val 0 - 4)) p) <
          TenFastMesh.requiredFast r (TenFastMesh.qTableOfDeg r (TenFastMesh.buildMesh S).deg ds)) = _
        rw [hmdeg, hcap, hkfn, hreq]
        unfold Grades.B18Actual.TenGradeExit.one
        dsimp only
        rw [hregT, hvt, hsh_fin]; rfl⟩

def emptyMesh (C : Finset Tile) (w : Word) (m : TenFastMesh.FastMesh) (hm : m = TenFastMesh.buildMesh (region C w))
    (p : Empty.B18Actual.TenEmptyPrices.Profile) :
    StateM Book (Computed (Empty.B18Actual.TenEmptyPrices.check C w p)):=do
  let S:=region C w
  if hsh:m.shapedOk=false then
    return ⟨false,by
      subst hm
      have hf : (retained S).checkAll TenGrade.shaped = false := by rw [← TenFastMesh.shapedOk_eq]; exact hsh
      unfold Empty.B18Actual.TenEmptyPrices.check Empty.B18Actual.TenEmptyPay.blocked; dsimp only; rw [hf]; simp only [Bool.and_false, Bool.false_and]⟩
  else
    let q:=Empty.B18Actual.TenEmptyPrices.fee w C p
    let qt:=TenFastMesh.qTable q
    if hok:(TenFastMesh.validFast m.deg qt && S.checkAll (Empty.B18Actual.TenEmptyPay.absent q))=false then
      return ⟨false,by
        subst hm
        have hvf : (valid S q && S.checkAll (Empty.B18Actual.TenEmptyPay.absent q)) = false := by
          rw [← TenFastMesh.validFast_eq S q]; exact hok
        unfold Empty.B18Actual.TenEmptyPrices.check Empty.B18Actual.TenEmptyPay.blocked; dsimp only; rw [hvf]; rfl⟩
    else
      let f:=Empty.B18Actual.TenEmptyPrices.field w C p
      let old←get
      let row:=TenFastMesh.capsMesh m qt Empty.B18Actual.TenEmptyPay.rate f old
      set row.2
      return ⟨decide (row.1<Empty.B18Actual.TenEmptyPay.bound w q),by
        subst hm
        have hshT : (TenFastMesh.buildMesh S).shapedOk = true := Bool.eq_true_of_not_eq_false hsh
        have hsh_fin : (retained S).checkAll TenGrade.shaped = true := by rw [← TenFastMesh.shapedOk_eq]; exact hshT
        have hokT : (TenFastMesh.validFast (TenFastMesh.buildMesh S).deg qt && S.checkAll (Empty.B18Actual.TenEmptyPay.absent q)) = true :=
          Bool.eq_true_of_not_eq_false hok
        have hokS : (valid S q && S.checkAll (Empty.B18Actual.TenEmptyPay.absent q)) = true := by
          rw [← TenFastMesh.validFast_eq S q]; exact hokT
        have hcap : (TenFastMesh.capsMesh (TenFastMesh.buildMesh S) qt Empty.B18Actual.TenEmptyPay.rate f old).1 =
            TenGrade.cap Empty.B18Actual.TenEmptyPay.rate q f (retained S) :=
          TenFastMesh.capsMesh_eq hshT q Empty.B18Actual.TenEmptyPay.rate f old
        unfold Empty.B18Actual.TenEmptyPrices.check Empty.B18Actual.TenEmptyPay.blocked; dsimp only
        rw [hokS, hsh_fin, hcap]; rfl⟩

def emptyBankMesh (a b : Nat) (C : Finset Tile) (w : Word) (m : TenFastMesh.FastMesh) (hm : m = TenFastMesh.buildMesh (region C w)) :
    StateM Book (Computed (Empty.B18Actual.TenEmptyBanks.gate a b C w)):=do
  let n:=(Finset.univ.filter (fun i : Fin 10=>w.width i=0)).card
  match h:Empty.B18Actual.TenEmptyBanks.profile a b (min n 2) with
  | none=>return ⟨false,by unfold Empty.B18Actual.TenEmptyBanks.gate;change false=(match Empty.B18Actual.TenEmptyBanks.profile a b (min n 2) with | none=>false | some v=>Empty.B18Actual.TenEmptyPrices.check C w v);rw [h]⟩
  | some p=>
    let result←emptyMesh C w m hm p
    return ⟨result.val,by unfold Empty.B18Actual.TenEmptyBanks.gate;change result.val=(match Empty.B18Actual.TenEmptyBanks.profile a b (min n 2) with | none=>false | some v=>Empty.B18Actual.TenEmptyPrices.check C w v);rw [h];exact result.property⟩

def freeAtMesh (l : Stars.B18Actual.TenStarRates.Layer) (C : Finset Tile) (w : Word) (m : TenFastMesh.FastMesh) (hm : m = TenFastMesh.buildMesh (region C w)) :
    StateM Book (Computed (Types.B18Actual.TenTypedFree.check l C w)):=do
  let r:=Stars.B18Actual.TenStarRates.rates l
  let ds:=Types.B18Actual.TenTypedFree.deepFees l
  let o:=Stars.B18Actual.TenStarOrdinaryRates.cost l
  if first:TenFastMesh.starZeroFailsMesh m C w r ds o=true then
    return ⟨true,by
      have hf : Stars.B18Actual.TenStarZero.fails C w r ds o = true := by rw [← TenFastMesh.starZeroFailsMesh_eq, ← hm]; exact first
      change true=((Stars.B18Actual.TenStarZero.fails C w r ds o || _) || _);rw [hf];rfl⟩
  else
    let x←TenFastMesh.zeroMesh C w m hm r ds o (Grades.B18Actual.TenGradeBanks.table0 l) false
    if yes:x.val=true then return ⟨true,by
      have b:=x.property.symm.trans yes
      change true=((_ || Grades.B18Actual.TenGradeExit.zero C w r ds o (Grades.B18Actual.TenGradeBanks.table0 l) false) || _)
      rw [b];simp⟩
    else
      let y←TenFastMesh.zeroMesh C w m hm r ds o (Grades.B18Actual.TenGradeBanks.table1 l) true
      return ⟨y.val,by
        have a:Stars.B18Actual.TenStarZero.fails C w r ds o=false:=by
          rw [← TenFastMesh.starZeroFailsMesh_eq, ← hm]; exact Bool.eq_false_iff.mpr first
        have b:Grades.B18Actual.TenGradeExit.zero C w r ds o (Grades.B18Actual.TenGradeBanks.table0 l) false=false:=by
          rw [←x.property];cases h:x.val <;> simp_all
        change y.val=((Stars.B18Actual.TenStarZero.fails C w r ds o || _) || _)
        rw [a,b];exact y.property⟩

def freeMesh (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (m : TenFastMesh.FastMesh) (hm : m = TenFastMesh.buildMesh (region C (Fans.B18Actual.FanChart.word r))) :
    StateM Book (Computed (Types.B18Actual.TenTypedFree.hit a b C r)):=do
  if empty:r.ear.isNone=true then
    let hitLayer:=fun l=>Stars.B18Actual.TenStarRates.a l==a && Stars.B18Actual.TenStarRates.b l==b && Stars.B18Actual.TenStarRates.ear l==0
    let query:=fun l=>hitLayer l && Types.B18Actual.TenTypedFree.check l C (Fans.B18Actual.FanChart.word r)
    let act : (l:Stars.B18Actual.TenStarRates.Layer)→StateM Book (Computed (query l)):=fun l=>do
      if yes:hitLayer l=true then
        let cost←freeAtMesh l C (Fans.B18Actual.FanChart.word r) m hm
        return ⟨cost.val,by simpa [query,yes] using cost.property⟩
      else return ⟨false,by simp [query,yes]⟩
    let total←any query act (List.finRange 6)
    return ⟨total.val,by simpa [Types.B18Actual.TenTypedFree.hit,empty,query,hitLayer] using total.property⟩
  else return ⟨false,by simp [Types.B18Actual.TenTypedFree.hit,empty]⟩

def movedMesh (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (m : TenFastMesh.FastMesh) (hm : m = TenFastMesh.buildMesh (region C (Fans.B18Actual.FanChart.word r))) :
    StateM Book (Computed (Marked.B18Actual.TenMovedMarked.hits a b C r)):=do
  if has:r.ear.isSome=true then
    let w:=Fans.B18Actual.FanChart.word r
    let e:=Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r)
    let applyPrice:=fun (i : Stars.B18Actual.TenStarMarkedRates.Marked) (fine : Bool)=>
      let l:=Stars.B18Actual.TenStarMarkedRates.layer i
      Grades.B18Actual.TenGradeExit.one C w e (Stars.B18Actual.TenStarRates.rates l) (Marked.B18Actual.TenMovedMarked.charges i a b)
        (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Stars.B18Actual.TenStarMarkedRates.adjacent i) (Stars.B18Actual.TenStarMarkedRates.double i) (Grades.B18Actual.TenGradeBanks.bank l fine) fine
    let act:=fun (i : Stars.B18Actual.TenStarMarkedRates.Marked) (fine : Bool)=>
      let l:=Stars.B18Actual.TenStarMarkedRates.layer i
      markedMesh C w m hm e (Stars.B18Actual.TenStarRates.rates l) (Marked.B18Actual.TenMovedMarked.charges i a b)
        (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Stars.B18Actual.TenStarMarkedRates.adjacent i) (Stars.B18Actual.TenStarMarkedRates.double i) (Grades.B18Actual.TenGradeBanks.bank l fine) fine
    let result←any (fun i=>[false,true].any (applyPrice i))
      (fun i=>any (applyPrice i) (act i) [false,true]) (List.finRange 2)
    return ⟨result.val,by simpa [Marked.B18Actual.TenMovedMarked.hits,Marked.B18Actual.TenMovedMarked.applies,has,applyPrice,w,e] using result.property⟩
  else return ⟨false,by simp [Marked.B18Actual.TenMovedMarked.hits,has]⟩

end DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerFares
