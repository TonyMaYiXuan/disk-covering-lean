module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels
public import DiskCovering.N30.Lower.B17.BareCollar.ChordFloor
public import DiskCovering.N30.Lower.B17.Rings.RingRows
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineModelCosts
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (dot sqNorm)
open NineAnnulus.Chart DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts
open Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur
open Rings.RingRows (pinNode centerNode faceNode ownerId innerId)
open scoped BigOperators Fin.NatCast

structure Price where
  grid : ℕ
  w : Array ℕ
  d : Array ℤ
  chords : Bool
  deriving Inhabited


def readScaledPriceCS : StateT Exact.Certificate.CompactStream.Cursor Option Price := do
  let g ← Exact.Certificate.CompactStream.readNat
  let sp ← Exact.Certificate.CompactStream.readNat
  if sp == 0 then fun _ => none else
  let ch ← Exact.Certificate.CompactStream.readNat
  let w ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat
  let d ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt
  let z : ℤ := (sp : ℤ)
  return ⟨g, w, d.map (· * z), ch == 1⟩

def decodeScaledPricesCS (p : Exact.Certificate.CompactStream.Payload) : Array Price :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readScaledPriceCS)).getD [] |>.toArray

abbrev Site:=Fin 88
abbrev Pair:=Site×Site
def radial : List Pair:=(List.finRange 17).flatMap fun j=>
  [(pinNode j,centerNode (ownerId j)),(pinNode j,centerNode (ownerId (j+1)))]
def label : Mark→Fin 30
  | .inl j=>ownerId j
  | .inr i=>⟨17+i.val,by omega⟩
def faceLeg (n : ℕ) (v : Fin 30) : Pair:=(faceNode (n:Fin 41),centerNode v)
def front : List Pair:=(faces (word balanced)).zipIdx.flatMap fun (t,i)=>
  [faceLeg i (label t.1),faceLeg i (label t.2.1),faceLeg i (label t.2.2)]
def central (g : Graph) : List Pair:=(sortCode g).zipIdx.flatMap fun (s,i)=>
  (s.sort (·≤·)).map fun v=>faceLeg (26+i) (innerId v)
def network (g : Graph):=radial++front++central g
def rows (g : Graph) (p : Price) : List (Row 88):=
  (((network g).zip p.w.toList).map fun (e,q)=>rodRow e.1 e.2 ((q:ℚ)/p.grid) 1) ++
    (List.finRange 17).map fun j=>pinRow (pinNode j) ((p.d.getD j.val 0:ℚ)/2^32)
def charge (b : Bool) : ℚ:=if b then 1/2 else 0
def floor (b : Bool) : ℚ:=if b then BareCollar.ChordFloor.lower else DiskCovering.N30.Lower.B17.FourDeep.anchorFloor
def objective (b : Bool):=Classification.UnifiedKernels.OriginalTerms.polygon (n:=88) (charge b)
    ((List.finRange 17).map fun j=>(pinNode j,pinNode (j+1)))
def accept (g : Graph) (p : Price):=decide (0<p.grid ∧ p.grid≤1024 ∧ p.w.size=157 ∧
    p.d.size=17 ∧ (network g).length=157 ∧ (sortCode g).length=15) &&
    Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ (floor p.chords) (rows g p) (objective p.chords)

def receipts : List Graph→List Price→Bool
  | [],[]=>true
  | g::gs,p::ps=>accept g p && receipts gs ps
  | _,_=>false
theorem lookup {gs : List Graph} {ps : List Price} (ok : receipts gs ps=true)
    {g : Graph} (hg : g∈gs) : ∃p,accept g p=true:=by
  induction gs generalizing ps with
  | nil=>simp at hg
  | cons u rest ih=>
    cases ps with
    | nil=>simp [receipts] at ok
    | cons p more=>
      obtain ⟨first,tail⟩:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp hg with rfl|later
      · exact ⟨p,first⟩
      · exact ih tail later

theorem pin_floor {r : ℝ} (T : Realized (word balanced) r) (z : Site→Point)
    (pin : ∀i,z (pinNode i)=T.pin i) (b : Bool) :
    (floor b : ℝ)≤eval z (objective b):=by
  rw [objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,pin]
  cases b
  · have h:=T.anchor
    have pos (j : Fin 17) : pos17 (j.val+1)=j+1:=by apply Fin.ext;rfl
    simp only [pos] at h
    simp only [floor,charge,Bool.false_eq_true,ite_false,Rat.cast_zero,zero_mul,
      add_zero,div_eq_mul_inv,←Finset.sum_mul]
    rw [one_div,mul_comm] at h; exact h
  · obtain ⟨g,closed,domain⟩:=T.angles
    have h:=BareCollar.ChordFloor.price rfl g closed (fun i=>⟨(domain i).1,(domain i).2.1⟩)
    change (BareCollar.ChordFloor.lower:ℝ)≤_
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    have eq : sqDist (T.pin i) (T.pin (i+1))=2-2*dot (T.pin i) (T.pin (i+1)) := by
      have h1:=T.unit i;have h2:=T.unit (i+1)
      dsimp [sqDist,sqNorm,dot] at h1 h2 ⊢;nlinarith only [h1,h2]
    rw [eq,(domain i).2.2.1,(domain i).2.2.2]
    simp only [charge,BareCollar.ChordFloor.charge,ite_true,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    ring

theorem impossible {r : ℝ} (T : Realized (word balanced) r) (pos : 0≤r) (hi : r≤upperRadius)
    (g : Graph) (p : Price) (ok : accept g p=true) (z : Site→Point)
    (pins : ∀i,z (pinNode i)=T.pin i)
    (legs : ∀e∈network g,sqDist (z e.1) (z e.2)≤r^2) : False:=by
  apply Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ (floor p.chords) _ _ (Bool.and_eq_true_iff.mp ok).2 z _ (pin_floor T z pins _)
  intro q mem
  rcases List.mem_append.mp mem with rod|unit
  · obtain ⟨⟨e,m⟩,he,rfl⟩:=List.mem_map.mp rod
    apply rod_at_radius _ _ _ _ _ _ pos hi (by norm_num)
    simpa only [Rat.cast_one,one_mul] using legs e (List.of_mem_zip he).1
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp unit
    exact pin_at_unit _ _ _ _ (by rw [pins];exact T.unit i)

end DiskCovering.N30.Lower.B17.Whole.Nine.NineModelCosts
