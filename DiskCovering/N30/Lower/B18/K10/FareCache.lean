module

public import DiskCovering.N30.Lower.B18.K10.Single.Star
public import DiskCovering.N30.Lower.B18.K10.Canonical
meta import DiskCovering.N30.Lower.B18.K10.Single.Star

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Grades.B18Actual.TenGradeExit
open DiskCovering.N30.Lower.B17 B17.FullStars.FullStarRates
open scoped BigOperators

structure Key where
  a : Int
  g0 : Int
  g1 : Int
  g2 : Int
  b0 : Int
  b1 : Int
  b2 : Int
  deriving BEq, Hashable, DecidableEq

def key (r : Weights) : Key:=⟨r.area,r.angle 0,r.angle 1,r.angle 2,r.edge 0,r.edge 1,r.edge 2⟩
def decode (k : Key) : Weights:=⟨k.a,![k.g0,k.g1,k.g2],![k.b0,k.b1,k.b2]⟩
theorem decode_key (r : Weights) : decode (key r)=r:=by
  cases r with
  | mk a g b=>
    unfold decode key
    congr 1 <;> funext i <;> fin_cases i <;> rfl

structure Stored where
  recipe : Key
  cost : ℚ
  exact_cost : cost=fare (decode recipe)

abbrev Book := Std.HashMap Key Stored

def axisArr (r : Weights) (v : Fin 3) : Array Int :=
  Array.ofFn fun i : Index =>
    B17.FullStars.Faces.FullFaceGrid.tick r.area (r.angle v) (r.edge v) (tickAt i)

private theorem axisArr_getD (r : Weights) (v : Fin 3) (i : Index) :
    (axisArr r v).getD i.val 0 = (axis r v).get i := by
  unfold axisArr axis
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some,
    Exact.Certificate.FiniteTable.vector_get_ofFn]

def rowMax (y z : Array Int) (i : Nat) (xi : Int) : Nat → Int → Int
  | 0, acc => max acc (xi + y.getD 0 0 + z.getD (180 - i) 0)
  | j + 1, acc =>
    rowMax y z i xi j (max acc (xi + y.getD (j + 1) 0 + z.getD (180 - i - (j + 1)) 0))

private theorem le_rowMax_acc (y z : Array Int) (i : Nat) (xi : Int) :
    ∀ m acc, acc ≤ rowMax y z i xi m acc
  | 0, _ => le_max_left _ _
  | m + 1, _ => (le_max_left _ _).trans (le_rowMax_acc y z i xi m _)

private theorem le_rowMax_elem (y z : Array Int) (i : Nat) (xi : Int) :
    ∀ m acc j, j ≤ m → xi + y.getD j 0 + z.getD (180 - i - j) 0 ≤ rowMax y z i xi m acc
  | 0, acc, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [rowMax]
  | m + 1, acc, j, hj => by
    by_cases h : j = m + 1
    · subst h
      exact (le_max_right _ _).trans (le_rowMax_acc y z i xi m _)
    · exact le_rowMax_elem y z i xi m _ j (by omega)

private theorem rowMax_le (y z : Array Int) (i : Nat) (xi B : Int) :
    ∀ m acc, acc ≤ B → (∀ j, j ≤ m → xi + y.getD j 0 + z.getD (180 - i - j) 0 ≤ B) →
      rowMax y z i xi m acc ≤ B
  | 0, acc, ha, hf => max_le ha (by simpa using hf 0 (le_refl 0))
  | m + 1, acc, ha, hf =>
    rowMax_le y z i xi B m _ (max_le ha (hf (m + 1) (le_refl _))) (fun j hj => hf j (by omega))

def gridLoop (x y z : Array Int) : Nat → Int → Int
  | 0, acc => rowMax y z 0 (x.getD 0 0) 180 acc
  | i + 1, acc => gridLoop x y z i (rowMax y z (i + 1) (x.getD (i + 1) 0) (180 - (i + 1)) acc)

private theorem le_gridLoop_acc (x y z : Array Int) :
    ∀ n acc, acc ≤ gridLoop x y z n acc
  | 0, acc => le_rowMax_acc y z 0 (x.getD 0 0) 180 acc
  | n + 1, acc => (le_rowMax_acc y z (n + 1) _ _ acc).trans (le_gridLoop_acc x y z n _)

private theorem le_gridLoop_elem (x y z : Array Int) :
    ∀ n acc i j, i ≤ n → j ≤ 180 - i →
      x.getD i 0 + y.getD j 0 + z.getD (180 - i - j) 0 ≤ gridLoop x y z n acc
  | 0, acc, i, j, hi, hj => by
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rowMax_elem y z 0 (x.getD 0 0) 180 acc j hj
  | n + 1, acc, i, j, hi, hj => by
    by_cases h : i = n + 1
    · subst h
      exact (le_rowMax_elem y z (n + 1) (x.getD (n + 1) 0) (180 - (n + 1)) acc j hj).trans
        (le_gridLoop_acc x y z n _)
    · exact le_gridLoop_elem x y z n _ i j (by omega) hj

private theorem gridLoop_le (x y z : Array Int) (B : Int) :
    ∀ n acc, acc ≤ B →
      (∀ i j, i ≤ n → j ≤ 180 - i → x.getD i 0 + y.getD j 0 + z.getD (180 - i - j) 0 ≤ B) →
      gridLoop x y z n acc ≤ B
  | 0, acc, ha, hf => rowMax_le y z 0 (x.getD 0 0) B 180 acc ha (fun j hj => hf 0 j (le_refl 0) hj)
  | n + 1, acc, ha, hf =>
    gridLoop_le x y z B n _
      (rowMax_le y z (n + 1) (x.getD (n + 1) 0) B (180 - (n + 1)) acc ha
        (fun j hj => hf (n + 1) j (le_refl _) hj))
      (fun i j hi hj => hf i j (by omega) hj)

def gridFast (r : Weights) : Int :=
  let x := axisArr r 0
  let y := axisArr r 1
  let z := axisArr r 2
  gridLoop x y z 180 (x.getD 0 0 + y.getD 0 0 + z.getD 180 0)

private theorem gridLoop_eq_grid (r : Weights) (n : Nat) (hn : n = 180) :
    let x := axisArr r 0
    let y := axisArr r 1
    let z := axisArr r 2
    gridLoop x y z n (x.getD 0 0 + y.getD 0 0 + z.getD 180 0) = grid r := by
  let x := axisArr r 0
  let y := axisArr r 1
  let z := axisArr r 2
  have hterm (i j : Index) (hsum : j.val ≤ 180 - i.val) :
      x.getD i.val 0 + y.getD j.val 0 + z.getD (180 - i.val - j.val) 0 =
        (axis r 0).get i + (axis r 1).get (take i j) + (axis r 2).get (last i j) := by
    have ht : take i j = j := Fin.ext (by dsimp [take]; omega)
    have hl : last i j = ⟨180 - i.val - j.val, by omega⟩ := Fin.ext (by dsimp [last, take]; omega)
    rw [ht, hl, ← axisArr_getD r 0 i, ← axisArr_getD r 1 j, ← axisArr_getD r 2 ⟨180 - i.val - j.val, by omega⟩]
  have hgrid_cell (i j : Index) :
      (axis r 0).get i + (axis r 1).get (take i j) + (axis r 2).get (last i j) ≤ grid r := by
    let line := fun (a b : Index) => (axis r 0).get a + (axis r 1).get (take a b) + (axis r 2).get (last a b)
    have ha : line i j ≤ peak (line i) := Finset.le_sup' (line i) (Finset.mem_univ j)
    have hb : peak (line i) ≤ grid r := Finset.le_sup' (fun a => peak (line a)) (Finset.mem_univ i)
    exact ha.trans hb
  have hle : gridLoop x y z n (x.getD 0 0 + y.getD 0 0 + z.getD 180 0) ≤ grid r := by
    apply gridLoop_le x y z (grid r) n
    · have h0 : x.getD 0 0 + y.getD 0 0 + z.getD 180 0 =
          (axis r 0).get ⟨0, by decide⟩ + (axis r 1).get (take ⟨0, by decide⟩ ⟨0, by decide⟩) +
            (axis r 2).get (last ⟨0, by decide⟩ ⟨0, by decide⟩) :=
        hterm ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
      rw [h0]
      exact hgrid_cell ⟨0, by decide⟩ ⟨0, by decide⟩
    · intro i j hi hj
      let I : Index := ⟨i, by omega⟩
      let J : Index := ⟨j, by omega⟩
      have h0 : x.getD i 0 + y.getD j 0 + z.getD (180 - i - j) 0 =
          (axis r 0).get I + (axis r 1).get (take I J) + (axis r 2).get (last I J) :=
        hterm I J hj
      rw [h0]
      exact hgrid_cell I J
  have hge : grid r ≤ gridLoop x y z n (x.getD 0 0 + y.getD 0 0 + z.getD 180 0) := by
    let line := fun (a b : Index) => (axis r 0).get a + (axis r 1).get (take a b) + (axis r 2).get (last a b)
    have hrow (i : Index) : peak (line i) ≤ gridLoop x y z n (x.getD 0 0 + y.getD 0 0 + z.getD 180 0) := by
      refine Finset.sup'_le Finset.univ_nonempty (line i) fun j _ => ?_
      let jt : Index := take i j
      have hjt : jt.val ≤ 180 - i.val := by dsimp [jt, take]; omega
      have htt : take i jt = take i j := Fin.ext (by dsimp [jt, take]; omega)
      have hlt : last i jt = last i j := Fin.ext (by dsimp [jt, last, take]; omega)
      have h0 := hterm i jt hjt
      rw [htt, hlt] at h0
      change line i j ≤ _
      dsimp only [line]
      rw [← h0]
      exact le_gridLoop_elem x y z n _ i.val jt.val (by have := i.isLt; omega) hjt
    change peak (fun i => peak (line i)) ≤ _
    exact Finset.sup'_le Finset.univ_nonempty (fun i => peak (line i)) fun i _ => hrow i
  exact le_antisymm hle hge

theorem gridFast_eq (r : Weights) : gridFast r = grid r := gridLoop_eq_grid r 180 rfl

def fareFast (r : Weights) : ℚ :=
  max (collapsed r) ((gridFast r : ℚ) / B17.FullStars.Faces.FullFaceGrid.unit + edgeError r)

theorem fareFast_eq (r : Weights) : fareFast r = fare r := by
  unfold fareFast fare
  rw [gridFast_eq]

def fill (book : Book) (r : Weights) : Book:=
  let k:=key r
  if book.contains k then book else book.insert k ⟨k,fareFast r,by change fareFast r=fare (decode (key r));rw [fareFast_eq,decode_key]⟩

def lookup (book : Book) (r : Weights) : ℚ:=
  match book[key r]? with
  | some s=>if s.recipe=key r then s.cost else fare r
  | none=>fare r

theorem lookup_eq (book : Book) (r : Weights) : lookup book r=fare r:=by
  unfold lookup
  split
  · rename_i s _
    split
    · rename_i h
      rw [s.exact_cost,h,decode_key]
    · rfl
  · rfl

abbrev Computed (v : Bool) := {b : Bool // b=v}

def any {α : Type} (f : α→Bool) (act : (x : α)→StateM Book (Computed (f x))) :
    (xs : List α)→StateM Book (Computed (xs.any f))
  | []=>pure ⟨false,rfl⟩
  | x::xs=>do
    let h←act x
    if yes:h.val=true then return ⟨true,by simp [List.any_cons,←h.property,yes]⟩
    else
      let rest←any f act xs
      return ⟨rest.val,by rw [rest.property,List.any_cons,←h.property];cases hv:h.val <;> simp_all⟩

def all {α : Type} (f : α→Bool) (act : (x : α)→StateM Book (Computed (f x))) :
    (xs : List α)→StateM Book (Computed (xs.all f))
  | []=>pure ⟨true,rfl⟩
  | x::xs=>do
    let h←act x
    if no:h.val=false then return ⟨false,by simp [List.all_cons,←h.property,no]⟩
    else
      let rest←all f act xs
      return ⟨rest.val,by rw [rest.property,List.all_cons,←h.property];cases hv:h.val <;> simp_all⟩

def quotes (S : Finset Tile) (q : Interior→Price) (r : Rate) (bank : Bank) (fine : Bool) :=
  let F:=retained S
  let sample:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.recipe r q (field S bank fine) F
  fun (b : Book)=>
    let more:=(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F).foldl (fun book t=>fill book (sample t)) b
    ((∑t∈F,lookup more (sample t)),more)

theorem quotes_eq (S : Finset Tile) (q : Interior→Price) (r : Rate) (bank : Bank) (fine : Bool) (b : Book) :
    (quotes S q r bank fine b).1=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S bank fine) (retained S):=by
  simp only [quotes,lookup_eq,DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap]

def zero (C : Finset Tile) (w : Word) (r : Rate) (ds : Option (Price×Price))
    (tariff : B17.FullStars.FullStarPolygon.Key→ℚ) (bank : Bank) (fine : Bool) :
    StateM Book (Computed (Grades.B18Actual.TenGradeExit.zero C w r ds tariff bank fine)):=do
  let S:=region C w
  let q:=Stars.B18Actual.TenStarZero.fees r S ds
  if failed:(valid S q && (retained S).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped)=false then
    return ⟨false,by change false=(_ && _);rw [failed];rfl⟩
  else
    let current←get
    let row:=quotes S q r bank fine current
    set row.2
    let total:=∑i:Fin 10,(w.width i:ℚ)*tariff (Stars.B18Actual.TenStarZero.key S (.inl i))
    return ⟨decide (row.1+total<Stars.B18Actual.TenStarZero.required r q),by
      have yes:(valid S q && (retained S).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped)=true:=by cases h:(valid S q && (retained S).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped) <;> simp_all
      change decide (row.1+total<Stars.B18Actual.TenStarZero.required r q)=((valid S q && (retained S).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped) &&
        decide (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S bank fine) (retained S)+total<Stars.B18Actual.TenStarZero.required r q))
      rw [yes,show row.1=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S bank fine) (retained S) from quotes_eq ..];rfl⟩

def single (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) : StateM Book (Computed (Single.B18Actual.TenSingleStar.blocked 2 5 C r)):=do
  if e:r.ear.isNone=false then return ⟨false,by simp [Single.B18Actual.TenSingleStar.blocked,e]⟩
  else
    let positive:r.ear.isNone=true:=by cases h:r.ear.isNone <;> simp_all
    let w:=Fans.B18Actual.FanChart.word r
    let fares:=fun l v f=>Single.B18Actual.TenSingleStar.prices l C w v f
    let byAngle:=fun l v=>any (fares l v) (fun f=>zero C w (Stars.B18Actual.TenStarRates.rates l) (Single.B18Actual.TenSingleStar.fees l v)
      (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Grades.B18Actual.TenGradeBanks.bank l f) f) [false,true]
    let byLayer:=fun l=>any (fun v=>[false,true].any (fares l v)) (byAngle l) (Single.B18Actual.TenSingleStar.axis l)
    let result←any (fun l=>(Single.B18Actual.TenSingleStar.axis l).any (fun v=>[false,true].any (fares l v))) byLayer Single.B18Actual.TenSingleStar.donors
    return ⟨result.val,by simpa [Single.B18Actual.TenSingleStar.blocked,positive,fares,w] using result.property⟩

def maskSet (m : Nat) : Finset (Fin 10) :=
  (Finset.univ : Finset (Fin 10)).filter fun i => m.testBit i.val

def finsetMask (A : Finset (Fin 10)) : Nat := ∑ i ∈ A, 2 ^ i.val

private theorem maskSet_finsetMask :
    ∀ A : Finset (Fin 10), maskSet (finsetMask A) = A ∧ finsetMask A < 1024 := by
  native_decide

def choiceList (a b : Nat) : List DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code :=
  (List.range 1024).flatMap fun m =>
    let A := maskSet m
    if decide (A.card = a + b + 2 ∧ Caps.B18Actual.CapCombinatorics.eligible A ∧
        (Caps.B18Actual.CapCombinatorics.doubleStarts A).card ≤ 1) then
      let hasDouble := decide (Caps.B18Actual.CapCombinatorics.doubleStarts A).Nonempty
      (List.finRange 10).flatMap fun l =>
        if decide (l ∈ A) then
          (List.finRange 10).flatMap fun r =>
            if decide (r ∈ A ∧ l ≠ r ∧
                (Caps.Single.B18Actual.OneCap.Physical.fan A l r).card = a + 2 ∧
                (Caps.Single.B18Actual.OneCap.Physical.fan A r l).card = b + 2) then
              (if hasDouble then [false, true] else [false]).map fun s => ⟨A, l, r, s⟩
            else []
        else []
    else []

theorem mem_choiceList {a b : Nat} {c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code}
    (hc : c ∈ DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices a b) :
    c ∈ choiceList a b := by
  unfold DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.eligibleSets at hc
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
    Finset.mem_univ, true_and] at hc
  rcases hc with ⟨A, ⟨⟨_, helig, hcard1⟩, hcardA⟩, l, hl, r, ⟨hr, hne, hfl, hfr⟩, s, hs, rfl⟩
  unfold choiceList
  refine List.mem_flatMap.mpr ⟨finsetMask A, List.mem_range.mpr (maskSet_finsetMask A).2, ?_⟩
  have hA : maskSet (finsetMask A) = A := (maskSet_finsetMask A).1
  have h1 : decide (A.card = a + b + 2 ∧ Caps.B18Actual.CapCombinatorics.eligible A ∧
      (Caps.B18Actual.CapCombinatorics.doubleStarts A).card ≤ 1) = true :=
    decide_eq_true ⟨hcardA, helig, hcard1⟩
  have h2 : decide (l ∈ A) = true := decide_eq_true hl
  have h3 : decide (r ∈ A ∧ l ≠ r ∧
      (Caps.Single.B18Actual.OneCap.Physical.fan A l r).card = a + 2 ∧
      (Caps.Single.B18Actual.OneCap.Physical.fan A r l).card = b + 2) = true :=
    decide_eq_true ⟨hr, hne, hfl, hfr⟩
  dsimp only
  rw [hA, h1]; simp only [ite_true]
  refine List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩
  rw [h2]; simp only [ite_true]
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩
  rw [h3]; simp only [ite_true]
  refine List.mem_map.mpr ⟨s, ?_, rfl⟩
  cases s with
  | false => split_ifs <;> simp
  | true =>
    have hd : decide (Caps.B18Actual.CapCombinatorics.doubleStarts A).Nonempty = true :=
      decide_eq_true (hs rfl)
    simp [hd]

end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache
