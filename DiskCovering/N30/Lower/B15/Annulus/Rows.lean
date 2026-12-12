module

public import DiskCovering.N30.Lower.B16.Individual.HermitianSound
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus
open Geometry.Basic (cross length sqNorm)

open B16.Individual.Hermitian

abbrev Site := Fin 73
def site (i : Nat) : Site := ⟨i%73,Nat.mod_lt _ (by decide)⟩
def owner (i : Nat) : Site := site (15+i%15)
def shell (i : Nat) : Site := site (30+i)
def diff (i j : Site) : Energy.Graph.IntegerGram.Vector 73 := [(i,1),(j,-1)]
def full (w : List Nat) : Bool := decide (10<w.length ∨ w.sum=15)
def countBefore (w : List Nat) (i : Nat) := (w.take i).sum

def sourceVectors (w : List Nat) : List (Energy.Graph.IntegerGram.Vector 73) :=
  (List.range 15).flatMap (fun j => [diff (site j) (owner j),diff (site j) (owner (j+1))]) ++
    (List.range w.length).flatMap fun i =>
      let start := countBefore w i
      let m := (w[i]?).getD 0
      let s := shell i
      let q := site (30+w.length+i)
      let inward := (List.range m).map fun t =>
        [(site (start+t),1),(s,1),(owner (start+t),-1),(owner (start+t+1),-1)]
      inward ++ (if full w || decide (i+1<w.length) then
          [diff q s,diff q (owner (start+m)),diff q (shell ((i+1)%w.length))] else [])

abbrev Edge := Site × Site
def cycle (v : List Site) : List Edge :=
  (List.range v.length).map fun i => ((v[i]?).getD 0,(v[(i+1)%v.length]?).getD 0)

def anchorCycle := cycle ((List.range 15).map site)
def outerCycle := cycle ((List.range 15).map owner)
def cutCycle (w : List Nat) : List Edge :=
  if full w then cycle ((List.range w.length).map shell)
  else
    let faces := (List.range w.length).flatMap fun i =>
      let start := countBefore w i
      let m := (w[i]?).getD 0
      let fan := (List.range m).map fun t => [owner (start+t),owner (start+t+1),shell i]
      fan ++ (if i+1<w.length then [[shell i,owner (start+m),shell (i+1)]] else [])
    outerCycle ++ (faces.flatMap cycle).map Prod.swap

def areas (edges : List Edge) (p : Int) : List (Atom 73) :=
  edges.map fun e => ⟨e.1,e.2,0,-p⟩

def centralLegs (faces : List (List Nat)) : List (Energy.Graph.IntegerGram.Vector 73) :=
  faces.zipIdx.flatMap fun t => t.1.map fun v =>
    diff (site (56+t.2)) (site (if v<11 then 30+v else 52+(v-11)))

structure Row where
  faces : List (List Nat)
  word : List Nat
  weights : List Nat
  diag : List Int
  outerPrice : Nat
  cutPrice : Nat
  bits : Nat
  cols : List (Energy.Graph.IntegerGram.Vector 146)

def Row.rods (r : Row) : List (Incidence 73) :=
  ((((sourceVectors r.word) ++ centralLegs r.faces).zip r.weights).zipIdx).map fun e =>
    ⟨e.2,e.1.1,4*(e.1.2 : Int)⟩

def Row.anchors (r : Row) : List (Atom 73) :=
  r.diag.zipIdx.map fun e => ⟨site e.2,site e.2,4*e.1,0⟩

def den : Int := 1000000000
def radiusCap : ℚ := 218039432/10^9
def tri : ℚ := 12990381057/10^10
def floorArea : ℚ := 304325/100000
def ownerCap : ℚ := 43*tri-1/3
def cutCap (w : List Nat) : ℚ :=
  if full w then (28-(w.length : ℚ))*tri
  else (43-((w.sum : ℚ)+w.length-1))*tri

def Row.system (r : Row) : System 73 :=
  ⟨r.rods,r.anchors ++ areas outerCycle r.outerPrice ++
    areas (cutCycle r.word) r.cutPrice ++ areas anchorCycle (-den)⟩

def Row.budget (r : Row) : ℚ :=
  (r.rods.map (fun e => (e.weight : ℚ))).sum/4 + ownerCap*r.outerPrice +
    cutCap r.word*r.cutPrice

def checkRow (r : Row) : Bool :=
  decide (2≤r.word.length ∧ r.word.length≤13 ∧
    r.word.all (fun u => decide (u≤2))=true ∧
    (if full r.word then r.word.sum=15 else 0<r.word.sum ∧ r.word.sum<15) ∧
    r.weights.length=((sourceVectors r.word) ++ centralLegs r.faces).length ∧ r.diag.length=15 ∧
    (r.rods.all fun e => decide (0≤e.weight))=true ∧
    radiusCap^2*r.budget + (r.diag.sum : ℚ) < (den : ℚ)*floorArea) &&
    DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm 1024 r.system.form

abbrev ReaderCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α
def demandCS (b : Bool) : ReaderCS Unit := fun c => if b then some ((),c) else none


def demandUnitCS := demandCS
def readGramColumnCS : ReaderCS (Energy.Graph.IntegerGram.Vector 146 × Energy.Graph.IntegerGram.Vector 146) := do
  let c ← Exact.Certificate.CompactStream.readNat
  demandCS (decide (0 < c ∧ c ≤ 73))
  let mut xs : Energy.Graph.IntegerGram.Vector 146 := []
  let mut ys : Energy.Graph.IntegerGram.Vector 146 := []
  for _ in List.range c do
    let j ← Exact.Certificate.CompactStream.readNat
    let hj ← (fun cur => if h : j < 73 then some (⟨j, h⟩, cur) else none : ReaderCS (Fin 73))
    let x ← Exact.Certificate.CompactStream.readInt
    let y ← Exact.Certificate.CompactStream.readInt
    if x ≠ 0 then
      xs := (Fin.castAdd 73 hj, x) :: xs
      ys := (Fin.natAdd 73 hj, x) :: ys
    if y ≠ 0 then
      xs := (Fin.natAdd 73 hj, y) :: xs
      ys := (Fin.castAdd 73 hj, -y) :: ys
  return (xs, ys)

def readPhysicalRowCS (faces : List (List Nat)) : ReaderCS Row := do
  let k ← Exact.Certificate.CompactStream.readNat
  demandCS (decide (2≤k ∧ k≤13))
  let w ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat k
  let prices ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat
    ((sourceVectors w) ++ centralLegs faces).length
  let ds ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 15
  let big ← Exact.Certificate.CompactStream.readNat
  let small ← Exact.Certificate.CompactStream.readNat
  return ⟨faces,w,prices,ds,big,small,0,[]⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList (readPhysicalRowCS []))

def accepts (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat)) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map Row.word = ws) && rs.all checkRow

abbrev Checked := {rs : List Row // rs.all checkRow = true}

def checked (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat)) (h : accepts p ws = true) : Checked := by
  refine ⟨(decode p).getD [],?_⟩
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs => rw [accepts,hr] at h; exact (Bool.and_eq_true_iff.mp h).2

theorem checked_words (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat)) (h : accepts p ws = true) :
    (checked p ws h).val.map Row.word = ws := by
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have ha := h
    rw [accepts,hr] at ha
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1 : rs.map Row.word=ws)

noncomputable section

def area (es : List Edge) (z : Site → Point) : ℝ :=
  (es.map fun e => cross (z e.1) (z e.2)).sum / 2

private theorem area_term (e : Edge) (p : Int) (z : Site → Point) :
    (B16.Individual.Hermitian.Atom.mk e.1 e.2 0 (-p)).energy z = 2*(p : ℝ)*cross (z e.1) (z e.2) := by
  by_cases h : e.1=e.2
  · simp [B16.Individual.Hermitian.Atom.energy, h, cross, mul_comm]
  · simp [B16.Individual.Hermitian.Atom.energy,h]

theorem area_sum (es : List Edge) (p : Int) (z : Site → Point) :
    ((areas es p).map (fun e => e.energy z)).sum = 4*(p : ℝ)*area es z := by
  induction es with
  | nil => simp [areas,area]
  | cons e es ih =>
    simp only [areas,List.map_cons,List.sum_cons,area_term] at ih ⊢
    unfold area at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    linarith

theorem weighted_le (rs : List (Incidence 73)) (z : Site → Point) (R : ℝ)
    (hr : ∀ e ∈ rs, 0≤e.weight ∧ e.cost z≤R) :
    (rs.map fun e => (e.weight : ℝ)*e.cost z).sum ≤
    (rs.map fun e => (e.weight : ℝ)).sum*R := by
  induction rs with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hp,he⟩ := hr e List.mem_cons_self
    have ha := ih (fun f hf => hr f (List.mem_cons_of_mem _ hf))
    have hb := mul_le_mul_of_nonneg_left he (show 0≤(e.weight : ℝ) by exact_mod_cast hp)
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact add_le_add hb ha

theorem anchor_sum (r : Row) (z : Site → Point)
    (hu : ∀ j ∈ r.diag.zipIdx, sqNorm (z (site j.2))=1) :
    (r.anchors.map fun e => e.energy z).sum = 4*(r.diag.sum : ℝ) := by
  have each (l : List (Int × Nat)) (hh : ∀ j ∈ l, sqNorm (z (site j.2))=1) :
      (l.map fun j => (B16.Individual.Hermitian.Atom.mk (site j.2) (site j.2) (4*j.1) 0).energy z).sum =
        4*((l.map Prod.fst).sum : Int) := by
    induction l with
    | nil => simp
    | cons e l ih =>
      have hx := ih (fun j hj => hh j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [hx]
      simp [B16.Individual.Hermitian.Atom.energy, hh e List.mem_cons_self, Int.cast_mul, mul_add]
  simpa [Row.anchors,List.map_map,Function.comp_def] using each r.diag.zipIdx hu

def Valid (r : Row) : Prop := ∀ z : Site → Point,
  (∀ e ∈ r.rods, e.cost z ≤ (radiusCap : ℝ)^2) →
  (∀ j ∈ r.diag.zipIdx, sqNorm (z (site j.2))=1) →
  area outerCycle z ≤ (ownerCap : ℝ)*(radiusCap : ℝ)^2 →
  area (cutCycle r.word) z ≤ (cutCap r.word : ℝ)*(radiusCap : ℝ)^2 →
  (floorArea : ℝ) ≤ area anchorCycle z → False

theorem row_sound (r : Row) (h : checkRow r=true) : Valid r := by
  obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,_,_,_,_,_,hpos,hbudget⟩ := of_decide_eq_true ha
  intro z hrs hunit hOuter hCut hFloor
  have hp := physical_nonneg_schur 1024 r.system hg z
  simp only [Row.system,List.map_append,List.sum_append,area_sum,anchor_sum r z hunit] at hp
  have hr := weighted_le r.rods z ((radiusCap : ℝ)^2) (fun e he =>
    ⟨of_decide_eq_true (List.all_eq_true.mp hpos e he),hrs e he⟩)
  have hb : (radiusCap : ℝ)^2 * ((r.rods.map fun e => (e.weight : ℝ)).sum/4 +
      (ownerCap : ℝ)*r.outerPrice + (cutCap r.word : ℝ)*r.cutPrice) + (r.diag.sum : ℝ) <
      (den : ℝ)*(floorArea : ℝ) := by
    have hreal := (Rat.cast_lt (K := ℝ)).mpr hbudget
    simp only [Row.budget, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_list_sum, List.map_map, Function.comp_def] at hreal
    push_cast at hreal
    have hdiag : ∀ xs : List Int, (xs.map fun (k : Int) => (k : ℝ)).sum = (xs.sum : ℝ) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    simp only [List.map_map, Function.comp_def, Rat.cast_intCast] at hreal
    rw [hdiag] at hreal
    exact hreal
  push_cast at hp
  have ho := mul_le_mul_of_nonneg_left hOuter (by positivity : 0≤(r.outerPrice : ℝ))
  have hc := mul_le_mul_of_nonneg_left hCut (by positivity : 0≤(r.cutPrice : ℝ))
  norm_num [den] at hp hb
  nlinarith only [hp,hr,hb,ho,hc,hFloor]

end
end DiskCovering.N30.Lower.B15.Annulus
