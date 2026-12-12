module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureLocal
meta import DiskCovering.N30.Lower.B17.Curvature.CurvatureLocal

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureTiles
open DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge DiskCovering.N30.Lower.B17.Curvature.CurvatureIncidence DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenWord Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog
open FullStars.FullStarCoreLedger (lift)
open scoped BigOperators Fin.NatCast

def slot (t:Tile) (i:Fin 3):Site:=(t.sort (·≤·)).getD i.val 0
def word (t:Tile) (a b c:Fin 4):Code:=
  ⟨fun j=>if shellIndex j=slot t 0 then a else if shellIndex j=slot t 1 then b else
    if shellIndex j=slot t 2 then c else 0,none⟩
def raw (m:Fin 1038) (w:Code) (i:Fin 13):Nat:=Whole.Eleven.ElevenWord.degree m w (Unmarked.ZeroTaxOriginal.decode i)
def eligible (m:Fin 1038) (w:Code) (t:Tile):Prop:=
  (∀i:Fin 13,lift i∈t → 4≤raw m w i) ∧
  ∀i j:Fin 13,lift i∈t → lift j∈t → raw m w i=4 → raw m w j=4 →
    (base m).adj (Unmarked.ZeroTaxOriginal.decode i) (Unmarked.ZeroTaxOriginal.decode j)≠true
instance (m:Fin 1038) (w:Code) (t:Tile):Decidable (eligible m w t):=by unfold eligible;infer_instance

def test (m:Fin 1038) (w:Code) (t:Tile):Bool:=
  decide (eligible m w t→(FullStars.FullStarLookup.price rate m w t).isSome=true ∧ quote m w t≤ceiling m w t)
def checked (m:Fin 664):Bool:=
  let b:=Unmarked.Eleven.ZeroElevenBase.native m
  (tiles b).checkAll fun t => decide (∀a:Fin 4,∀l:Fin 4,∀r:Fin 4,test b (word t a l r) t=true)

def ucFrom (ts : Finset Tile) (t : Tile) (i : Site) : ℤ :=
  ∑ s ∈ ts, if t.erase i = t ∩ s then FullStars.FullStarSides.coefficient rate t s else 0

def edgeFeeFast (u0 u1 u2 : ℤ) (x0 x1 x2 : Site) (kt4 : Bool) (ts : Finset Tile)
    (b : Fin 1038) (w : Code) (t : Tile) (i : Site) : ℤ :=
  FullStars.FullStarTriangle.side rate b w i +
    (if i = x0 then u0 else if i = x1 then u1 else if i = x2 then u2 else ucFrom ts t i) -
    if kt4 = true ∧ i.val < 11 ∧ ∃ j ∈ t, j ≠ i ∧ j.val < 11 ∧ 0 < widthAt w (j.val : Rim) then
      rate.interface else 0

private theorem edgeFeeFast_eq (b : Fin 1038) (w : Code) (t : Tile) (i : Site) :
    let ts := tiles b
    let x0 := slot t 0; let x1 := slot t 1; let x2 := slot t 2
    edgeFeeFast (ucFrom ts t x0) (ucFrom ts t x1) (ucFrom ts t x2) x0 x1 x2
      (decide (FullStars.FullStarSides.kind t = 4)) ts b w t i =
      FullStars.FullStarTriangle.edgeFee rate b w t i := by
  dsimp only [edgeFeeFast, FullStars.FullStarTriangle.edgeFee, FullStars.FullStarSides.unitCoefficient, ucFrom]
  congr 1
  · congr 1
    split_ifs <;> subst_vars <;> rfl
  · simp

def offerFast (t : Tile) (wt : ℤ) (x y z : Site) (ax ay az ex ey ez : ℤ) : Option ℤ := do
  let i ← FullStars.FullStarLookup.index[FullStars.FullStarLookup.three wt ax ex ay ey az ez]?
  let q ← FullStars.FullStarLookup.numbers[i]?
  if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ t = {x, y, z} ∧
      q.w = wt ∧ q.a 0 = ax ∧ q.a 1 = ay ∧ q.a 2 = az ∧
      q.b 0 = ex ∧ q.b 1 = ey ∧ q.b 2 = ez then
    some q.fare
  else none

private theorem offerFast_eq (b : Fin 1038) (w : Code) (t : Tile) (x y z : Site) :
    offerFast t (FullStars.FullStarTriangle.weight rate b w t) x y z
      (FullStars.FullStarTriangle.angle rate b w x)
      (FullStars.FullStarTriangle.angle rate b w y)
      (FullStars.FullStarTriangle.angle rate b w z)
      (FullStars.FullStarTriangle.edgeFee rate b w t x)
      (FullStars.FullStarTriangle.edgeFee rate b w t y)
      (FullStars.FullStarTriangle.edgeFee rate b w t z) =
      FullStars.FullStarLookup.offer rate b w t (x, y, z) := by
  unfold offerFast FullStars.FullStarLookup.offer FullStars.FullStarLookup.query
    FullStars.FullStarTriangle.binds
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  congr 1; funext i; congr 1; funext q
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ t = {x, y, z}
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp [h1, h2, h3, h4]
  · have h' : ∀ P, (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ t = {x, y, z} ∧ P) ↔ False :=
      fun _ => ⟨fun ⟨a, b, c, d, _⟩ => h ⟨a, b, c, d⟩, False.elim⟩
    simp [h']

def priceFast (u0 u1 u2 : ℤ) (x0 x1 x2 : Site) (kt4 : Bool) (ts : Finset Tile)
    (b : Fin 1038) (w : Code) (t : Tile) : Option ℤ :=
  let wt := FullStars.FullStarTriangle.weight rate b w t
  let a0 := FullStars.FullStarTriangle.angle rate b w x0
  let a1 := FullStars.FullStarTriangle.angle rate b w x1
  let a2 := FullStars.FullStarTriangle.angle rate b w x2
  let e0 := edgeFeeFast u0 u1 u2 x0 x1 x2 kt4 ts b w t x0
  let e1 := edgeFeeFast u0 u1 u2 x0 x1 x2 kt4 ts b w t x1
  let e2 := edgeFeeFast u0 u1 u2 x0 x1 x2 kt4 ts b w t x2
  match offerFast t wt x0 x1 x2 a0 a1 a2 e0 e1 e2 with
  | some v => some v
  | none => match offerFast t wt x0 x2 x1 a0 a2 a1 e0 e2 e1 with
    | some v => some v
    | none => match offerFast t wt x1 x0 x2 a1 a0 a2 e1 e0 e2 with
      | some v => some v
      | none => match offerFast t wt x1 x2 x0 a1 a2 a0 e1 e2 e0 with
        | some v => some v
        | none => match offerFast t wt x2 x0 x1 a2 a0 a1 e2 e0 e1 with
          | some v => some v
          | none => offerFast t wt x2 x1 x0 a2 a1 a0 e2 e1 e0

private theorem priceFast_eq (b : Fin 1038) (w : Code) (t : Tile) :
    let ts := tiles b
    let x0 := slot t 0; let x1 := slot t 1; let x2 := slot t 2
    priceFast (ucFrom ts t x0) (ucFrom ts t x1) (ucFrom ts t x2) x0 x1 x2
      (decide (FullStars.FullStarSides.kind t = 4)) ts b w t =
      FullStars.FullStarLookup.price rate b w t := by
  dsimp only [priceFast]
  have he0 := edgeFeeFast_eq b w t (slot t 0)
  have he1 := edgeFeeFast_eq b w t (slot t 1)
  have he2 := edgeFeeFast_eq b w t (slot t 2)
  dsimp only at he0 he1 he2
  rw [he0, he1, he2, offerFast_eq, offerFast_eq, offerFast_eq, offerFast_eq, offerFast_eq, offerFast_eq]
  simp only [FullStars.FullStarLookup.price, FullStars.FullStarLookup.corners,
    FullStars.FullStarLookup.first, slot, Fin.val_zero, Fin.val_one, Fin.val_two]
  cases FullStars.FullStarLookup.offer rate b w t
      ((t.sort (· ≤ ·)).getD 2 0, (t.sort (· ≤ ·)).getD 1 0, (t.sort (· ≤ ·)).getD 0 0) <;> rfl

def testTileFast (ts inFaces : Finset Tile) (b : Fin 1038) (t : Tile) : Bool :=
  let x0 := slot t 0; let x1 := slot t 1; let x2 := slot t 2
  let u0 := ucFrom ts t x0; let u1 := ucFrom ts t x1; let u2 := ucFrom ts t x2
  let kt4 := decide (FullStars.FullStarSides.kind t = 4)
  let flatT : ℚ :=
    if t ∈ inFaces then
      (Faces.CurvatureFaceBank.coreMaximum : ℚ) / FullStars.Faces.FullFaceGrid.den +
        (countSides t : ℚ) * ((rate.span : ℚ) / 100000)
    else (Faces.CurvatureFaceBank.rimMaximum : ℚ) / FullStars.Faces.FullFaceGrid.den
  let mem13 := (List.finRange 13).filter (fun i => decide (lift i ∈ t))
  let adj13 := mem13.flatMap (fun i =>
    (mem13.filter (fun j => (base b).adj (Unmarked.ZeroTaxOriginal.decode i) (Unmarked.ZeroTaxOriginal.decode j))).map (i, ·))
  let as := if x0.val < 11 then List.finRange 4 else [0]
  let ls := if x1.val < 11 then List.finRange 4 else [0]
  let rs := if x2.val < 11 then List.finRange 4 else [0]
  as.all fun a => ls.all fun l => rs.all fun r =>
    let w := word t a l r
    let elig := mem13.all (fun i => decide (4 ≤ raw b w i)) &&
      adj13.all (fun p => !(decide (raw b w p.1 = 4) && decide (raw b w p.2 = 4)))
    if !elig then true else
      match priceFast u0 u1 u2 x0 x1 x2 kt4 ts b w t with
      | none => false
      | some v =>
        let ceil := flatT + (mem13.map (fun i => CurvatureMass.unit (FullStars.FullStarModel.key b w i))).sum
        decide (((v : ℚ) / FullStars.Faces.FullFaceGrid.den) ≤ ceil)

private theorem word_indep_0 (t : Tile) (h : ¬(slot t 0).val < 11) (a l r : Fin 4) :
    word t a l r = word t 0 l r := by
  unfold word
  congr 1; funext j
  have hne : shellIndex j ≠ slot t 0 := fun he => h (by
    have : (shellIndex j).val = j.val := rfl
    rw [← he, this]; exact j.isLt)
  simp [hne]

private theorem word_indep_1 (t : Tile) (h : ¬(slot t 1).val < 11) (a l r : Fin 4) :
    word t a l r = word t a 0 r := by
  unfold word
  congr 1; funext j
  have hne : shellIndex j ≠ slot t 1 := fun he => h (by
    have : (shellIndex j).val = j.val := rfl
    rw [← he, this]; exact j.isLt)
  simp [hne]

private theorem word_indep_2 (t : Tile) (h : ¬(slot t 2).val < 11) (a l r : Fin 4) :
    word t a l r = word t a l 0 := by
  unfold word
  congr 1; funext j
  have hne : shellIndex j ≠ slot t 2 := fun he => h (by
    have : (shellIndex j).val = j.val := rfl
    rw [← he, this]; exact j.isLt)
  simp [hne]

private theorem testTileFast_eq (b : Fin 1038) (t : Tile) :
    testTileFast (tiles b) (innerFaces b) b t =
      decide (∀ a : Fin 4, ∀ l : Fin 4, ∀ r : Fin 4, test b (word t a l r) t = true) := by
  have hmem13 : ∀ i : Fin 13, i ∈ (List.finRange 13).filter (fun i => decide (lift i ∈ t)) ↔ lift i ∈ t := by
    intro i; simp [List.mem_filter, List.mem_finRange]
  have hnodup13 : ((List.finRange 13).filter (fun i => decide (lift i ∈ t))).Nodup :=
    (List.nodup_finRange 13).filter _
  have helig (w : Code) :
      (((List.finRange 13).filter (fun i => decide (lift i ∈ t))).all (fun i => decide (4 ≤ raw b w i)) &&
        (((List.finRange 13).filter (fun i => decide (lift i ∈ t))).flatMap (fun i =>
          (((List.finRange 13).filter (fun i => decide (lift i ∈ t))).filter (fun j =>
            (base b).adj (Unmarked.ZeroTaxOriginal.decode i) (Unmarked.ZeroTaxOriginal.decode j))).map (i, ·))).all
          (fun p => !(decide (raw b w p.1 = 4) && decide (raw b w p.2 = 4)))) = decide (eligible b w t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, eligible]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j hi hj di dj hadj => ?_⟩
      rcases h2 (i, j) ⟨i, hi, j, ⟨hj, hadj⟩, rfl⟩ with h | h
      · exact h di
      · exact h dj
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨i, j⟩ ⟨i', hi', j', ⟨hj', hadj⟩, heq⟩
      cases heq
      by_cases di : raw b w i = 4
      · right; intro dj; exact h2 i j hi' hj' di dj hadj
      · left; exact di
  have hceil (w : Code) :
      flat b t + (((List.finRange 13).filter (fun i => decide (lift i ∈ t))).map
        (fun i => CurvatureMass.unit (FullStars.FullStarModel.key b w i))).sum = CurvatureCharge.ceiling b w t := by
    unfold CurvatureCharge.ceiling
    congr 1
    rw [← Finset.sum_filter]
    have hfs : ((List.finRange 13).filter (fun i => decide (lift i ∈ t))).toFinset =
        Finset.univ.filter (fun i : Fin 13 => lift i ∈ t) := by
      ext i; simp
    rw [← hfs, List.sum_toFinset _ hnodup13]
  have hstep (w : Code) :
      (let mem13 := (List.finRange 13).filter (fun i => decide (lift i ∈ t))
       let adj13 := mem13.flatMap (fun i =>
         (mem13.filter (fun j => (base b).adj (Unmarked.ZeroTaxOriginal.decode i) (Unmarked.ZeroTaxOriginal.decode j))).map (i, ·))
       let elig := mem13.all (fun i => decide (4 ≤ raw b w i)) &&
         adj13.all (fun p => !(decide (raw b w p.1 = 4) && decide (raw b w p.2 = 4)))
       if !elig then true else
         match priceFast (ucFrom (tiles b) t (slot t 0)) (ucFrom (tiles b) t (slot t 1))
             (ucFrom (tiles b) t (slot t 2)) (slot t 0) (slot t 1) (slot t 2)
             (decide (FullStars.FullStarSides.kind t = 4)) (tiles b) b w t with
         | none => false
         | some v =>
           let ceil := flat b t + (mem13.map (fun i => CurvatureMass.unit (FullStars.FullStarModel.key b w i))).sum
           decide (((v : ℚ) / FullStars.Faces.FullFaceGrid.den) ≤ ceil)) = test b w t := by
    dsimp only
    rw [helig w, priceFast_eq b w t, hceil w]
    unfold test CurvatureCharge.quote
    by_cases he : eligible b w t
    · simp only [decide_eq_true he, Bool.not_true, Bool.false_eq_true, ite_false]
      cases hp : FullStars.FullStarLookup.price rate b w t with
      | none => simp [he]
      | some v => simp [he]
    · simp [he]
  apply Bool.eq_iff_iff.mpr
  unfold testTileFast
  dsimp only
  simp only [List.all_eq_true, decide_eq_true_eq]
  change (∀ a ∈ (if (slot t 0).val < 11 then List.finRange 4 else [0]),
      ∀ l ∈ (if (slot t 1).val < 11 then List.finRange 4 else [0]),
      ∀ r ∈ (if (slot t 2).val < 11 then List.finRange 4 else [0]),
        (let mem13 := (List.finRange 13).filter (fun i => decide (lift i ∈ t))
         let adj13 := mem13.flatMap (fun i =>
           (mem13.filter (fun j => (base b).adj (Unmarked.ZeroTaxOriginal.decode i) (Unmarked.ZeroTaxOriginal.decode j))).map (i, ·))
         let w := word t a l r
         let elig := mem13.all (fun i => decide (4 ≤ raw b w i)) &&
           adj13.all (fun p => !(decide (raw b w p.1 = 4) && decide (raw b w p.2 = 4)))
         if !elig then true else
           match priceFast (ucFrom (tiles b) t (slot t 0)) (ucFrom (tiles b) t (slot t 1))
               (ucFrom (tiles b) t (slot t 2)) (slot t 0) (slot t 1) (slot t 2)
               (decide (FullStars.FullStarSides.kind t = 4)) (tiles b) b w t with
           | none => false
           | some v =>
             let ceil := flat b t + (mem13.map (fun i => CurvatureMass.unit (FullStars.FullStarModel.key b w i))).sum
             decide (((v : ℚ) / FullStars.Faces.FullFaceGrid.den) ≤ ceil)) = true) ↔ _
  simp_rw [hstep]
  constructor
  · intro h a l r
    by_cases h0 : (slot t 0).val < 11 <;> by_cases h1 : (slot t 1).val < 11 <;> by_cases h2 : (slot t 2).val < 11
    · exact h a (by simp [h0]) l (by simp [h1]) r (by simp [h2])
    · rw [word_indep_2 t h2]; exact h a (by simp [h0]) l (by simp [h1]) 0 (by simp [h2])
    · rw [word_indep_1 t h1]; exact h a (by simp [h0]) 0 (by simp [h1]) r (by simp [h2])
    · rw [word_indep_1 t h1, word_indep_2 t h2]; exact h a (by simp [h0]) 0 (by simp [h1]) 0 (by simp [h2])
    · rw [word_indep_0 t h0]; exact h 0 (by simp [h0]) l (by simp [h1]) r (by simp [h2])
    · rw [word_indep_0 t h0, word_indep_2 t h2]; exact h 0 (by simp [h0]) l (by simp [h1]) 0 (by simp [h2])
    · rw [word_indep_0 t h0, word_indep_1 t h1]; exact h 0 (by simp [h0]) 0 (by simp [h1]) r (by simp [h2])
    · rw [word_indep_0 t h0, word_indep_1 t h1, word_indep_2 t h2]; exact h 0 (by simp [h0]) 0 (by simp [h1]) 0 (by simp [h2])
  · intro h a _ l _ r _; exact h a l r

def checkedFast (m : Fin 664) : Bool :=
  let b := Unmarked.Eleven.ZeroElevenBase.native m
  let ts := tiles b
  let inFaces := innerFaces b
  ts.checkAll (testTileFast ts inFaces b)

@[csimp] theorem checked_eq_fast : checked = checkedFast := by
  funext m
  unfold checked checkedFast
  dsimp only
  exact congrArg (Finset.checkAll (tiles (Unmarked.Eleven.ZeroElevenBase.native m)))
    (funext fun t => (testTileFast_eq (Unmarked.Eleven.ZeroElevenBase.native m) t).symm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem slots:∀m:Fin 664,∀t∈tiles (Unmarked.Eleven.ZeroElevenBase.native m),∀j:Rim,shellIndex j∈t→
    shellIndex j=slot t 0 ∨ shellIndex j=slot t 1 ∨ shellIndex j=slot t 2:=by
  have h : ∀ m : Fin 664, (tiles (Unmarked.Eleven.ZeroElevenBase.native m)).checkAll (fun t =>
      decide (∀ j : Rim, shellIndex j ∈ t →
        shellIndex j = slot t 0 ∨ shellIndex j = slot t 1 ∨ shellIndex j = slot t 2)) = true := by
    native_decide
  intro m t ht j hj
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (h m) t ht) j hj

def value (w:Code) (s:Site):Fin 4:=if h:s.val<11 then
  ⟨widthAt w ⟨s.val,h⟩,by have:=(w.step ⟨s.val,h⟩).isLt;unfold widthAt advance;omega⟩ else 0

private theorem index : (∀j:Rim,(shellIndex j).val=j.val) ∧
    (∀i:Fin 13,∀j:Rim,Unmarked.ZeroTaxOriginal.decode i=.inl j→lift i=shellIndex j):=by decide +kernel

theorem represent (m:Fin 664) (t:Tile) (member:t∈tiles (Unmarked.Eleven.ZeroElevenBase.native m)) (w:Code):
    ∃(a b c:Fin 4),∀i:Fin 13,lift i∈t → raw (Unmarked.Eleven.ZeroElevenBase.native m) (word t a b c) i=
        raw (Unmarked.Eleven.ZeroElevenBase.native m) w i:=by
  let v:=fun i=>value w (slot t i)
  refine ⟨v 0,v 1,v 2,?_⟩
  intro i hi
  cases e:Unmarked.ZeroTaxOriginal.decode i with
  | inr j=>simp only [raw,e,Whole.Eleven.ElevenWord.degree]
  | inl j=>
    have here:shellIndex j∈t:=index.2 i j e ▸ hi
    have sub:value w (shellIndex j)=⟨widthAt w j,by
      have:=(w.step j).isLt;unfold widthAt advance;omega⟩:=by
      apply Fin.ext
      simp [value,index.1 j]
    have reads:(word t (v 0) (v 1) (v 2)).step j=value w (shellIndex j):=by
      dsimp only [word]
      split_ifs with h0 h1 h2
      · exact congrArg (value w) h0.symm
      · exact congrArg (value w) h1.symm
      · exact congrArg (value w) h2.symm
      · exfalso
        rcases slots m t member j here with p|p|p
        · exact h0 p
        · exact h1 p
        · exact h2 p
    have width:widthAt (word t (v 0) (v 1) (v 2)) j=widthAt w j:=by
      change ((word t (v 0) (v 1) (v 2)).step j).val-0=widthAt w j
      rw [reads,sub,Nat.sub_zero]
    simp only [raw,e,Whole.Eleven.ElevenWord.degree,width]

theorem local_bound {m:Fin 664} (book:checked m=true) (w:Code) (rules:DegreeRules (Unmarked.Eleven.ZeroElevenBase.native m) w)
    (t:Tile) (mem:t∈tiles (Unmarked.Eleven.ZeroElevenBase.native m)):
    (FullStars.FullStarLookup.price rate (Unmarked.Eleven.ZeroElevenBase.native m) w t).isSome=true ∧
      quote (Unmarked.Eleven.ZeroElevenBase.native m) w t≤ceiling (Unmarked.Eleven.ZeroElevenBase.native m) w t:=by
  let b:=Unmarked.Eleven.ZeroElevenBase.native m
  obtain ⟨x,y,z,R⟩:=represent m t mem w
  let v:=word t x y z
  have ok:eligible b v t:=by
    constructor
    · intro i h;rw [R i h];exact rules.lower _
    · intro i j hi hj di dj
      rw [R i hi] at di;rw [R j hj] at dj
      exact rules.isolated _ _ di dj
  have sample:=of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp book t mem) x y z
  have actual:=of_decide_eq_true sample ok
  have same:DiskCovering.N30.Lower.B17.Curvature.CurvatureLocal.agrees b t v w:=by
    intro i hi
    apply Fin.ext
    simp only [FullStars.FullStarModel.key,Fin.val_mk,show Whole.Eleven.ElevenWord.degree b v (Unmarked.ZeroTaxOriginal.decode i)=
      Whole.Eleven.ElevenWord.degree b w (Unmarked.ZeroTaxOriginal.decode i) from R i hi]
  have samePrice:=DiskCovering.N30.Lower.B17.Curvature.CurvatureLocal.amount same
  have h1 : (FullStars.FullStarLookup.price rate b w t).isSome=true:=by rw [←samePrice];exact actual.1
  have h2 : DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.quote b w t≤ceiling b w t:=by
    have qeq : DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.quote b w t=DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.quote b v t:=by
      dsimp only [DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.quote];rw [samePrice]
    rw [qeq,←DiskCovering.N30.Lower.B17.Curvature.CurvatureLocal.cap same]
    exact actual.2
  exact ⟨h1,h2⟩

end DiskCovering.N30.Lower.B17.Curvature.CurvatureTiles
