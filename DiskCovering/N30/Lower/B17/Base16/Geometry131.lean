module

public import DiskCovering.N30.Lower.B17.Base16.Geometry130
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip

def blocks : List Checked := [Block000.block]
def words : List (List Nat) := [Block000.words].flatten
def table := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 31 := by
  rw [table,DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Block000.size_eq]
  decide

def entry (i : Fin 31) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 31) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_word (i : Fin 31) : words[i.val]? = some (entry i).word := by
  have h := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Double.Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Double.Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Block000.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell minimum_anchors)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress
open Classification.MinimumWeights Classification.B17Profile.Outer.SeventeenProfile Classification.FaceStressModel B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
variable (A : Anchors M w) (C : MinimumCell M w) (hb : (original M).val.B=16)
variable (rev : Bool) {x : Fin (original M).val.m} {d : ℕ}
variable (R : Ring (original M).val ((original M).val.boundary.next C.first) x d) {src : Strip} (U : Window R rev src)

def outerSite (i : Fin 16) := ((original M).val.boundary.owner) (ownerIndex (a:=(original M).val.boundary.next C.first) rev hb i)
def outerPin (i : Fin 16) := reflect rev (originalPin M (pinIndex (a:=(original M).val.boundary.next C.first) rev hb i))

def other (p q t : Point) : Point:=(p.1+q.1-t.1,p.2+q.2-t.2)

structure OriginalSOO (i j : ℕ) where
  face : (((original M).val).Face)
  labels :
    let t:Fin 16:=((beginOwner src i+j:ℕ):Fin 16)
    Mark (original M).val rev face (outerSite M C hb rev t) (outerSite M C hb rev (t+1)) (R.shell (shellNumber R rev U i))
  reflected :
    let t:Fin 16:=((beginOwner src i+j:ℕ):Fin 16)
    let u:=placed M rev (outerSite M C hb rev t)
    let v:=placed M rev (outerSite M C hb rev (t+1))
    sqDist (placed M rev (R.shell (shellNumber R rev U i))) (other u v (outerPin M C hb rev (t+1)))≤
      (optimalRadius M.count)^2

include S A in
theorem originalSOO (hB : M.diagram.B=16) (hn : M.diagram.m=30) (two : C.inside=2) (side : d=1 ∨ d=2)
    (i j : ℕ) (hi : i<src.word.length) (hj : j<countSOO src i) : Nonempty (OriginalSOO M C hb rev R U i j):=by
  have off : i≠marker src:=by intro eq;simp [countSOO,eq] at hj
  rw [countSOO,ite_eq_right off] at hj
  let D:=(original M).val
  let a₀:=D.boundary.next C.first
  let v:=shellNumber R rev U i
  let k:=walkIndex rev (R.count v) (skip U.core src i+j)
  let h:=path D (R.base v) k
  let sh:=R.shell v
  let t:Fin 16:=((beginOwner src i+j:ℕ):Fin 16)
  obtain ⟨room,left,right,hook⟩:=sites R rev hb U side i j hi off hj
  change k<R.count v at room
  change ownerIndex (a:=a₀) rev hb t=(if rev then (((original M).val).boundary.next) h else h) at left
  change ownerIndex (a:=a₀) rev hb (t+1)=(if rev then h else (((original M).val).boundary.next) h) at right
  change pinIndex (a:=a₀) rev hb (t+1)=h at hook
  let notMark:=not_marked R rev U hi off
  obtain ⟨f,names,edges⟩:=R.soo v k room
  simp only [outside_offsets R v notMark] at names edges
  have succ : path D (R.base v) (k+1)=(((original M).val).boundary.next) h:=path_step D _ _
  rw [succ] at names edges
  have paid:=(original_rod M C hB hn S A two R side v notMark k room).2.2
  let u:=originalCenter M ((((original M).val).boundary.owner) h)
  let b:=originalCenter M ((((original M).val).boundary.owner) ((((original M).val).boundary.next) h))
  let p:=originalPin M h
  change sqDist (originalCenter M sh) (other b u p)≤_ at paid
  refine ⟨⟨f,?_,?_⟩⟩
  · change Mark D rev f ((((original M).val).boundary.owner) (ownerIndex (a:=a₀) rev hb t))
      ((((original M).val).boundary.owner) (ownerIndex (a:=a₀) rev hb (t+1))) sh
    rw [left,right]
    have has : sh∈f.val:=by rw [names];simp [sh]
    cases rev
    · exact ⟨edges,has,shell_ne R v _,shell_ne R v _⟩
    · exact ⟨edges,has,shell_ne R v _,shell_ne R v _⟩
  · change sqDist (placed M rev sh) (other (placed M rev (outerSite M C hb rev t))
      (placed M rev (outerSite M C hb rev (t+1))) (outerPin M C hb rev (t+1)))≤_
    simp only [outerSite,outerPin,placed,left,right,hook]
    have comm (a b p : Point) : other a b p=other b a p:=by
      dsimp [other];apply Prod.ext <;> ring
    cases rev
    · change sqDist (originalCenter M sh) (other u b p)≤_;rw [comm];exact paid
    · change sqDist (reflect true (originalCenter M sh)) (other (reflect true b) (reflect true u) (reflect true p))≤_
      rw [show other (reflect true b) (reflect true u) (reflect true p)=reflect true (other b u p) from
        (reflect_mirror true b u p).symm,reflect_dist];exact paid

def SubscribedRods (M : StrictModel ρ) (w : Leg (original M).val→ℝ) : Prop:=
  ∀ (C : MinimumCell M w),C.inside=2 → ∀ hb : (original M).val.B=16,∀ rev : Bool,
  ∀ (x : Fin (original M).val.m) (d : ℕ)
    (R : Ring (original M).val ((original M).val.boundary.next C.first) x d),d=1 ∨ d=2 →
    ∀ (src : Strip) (U : Window R rev src) (i j : ℕ),
      i<src.word.length → j<countSOO src i → Nonempty (OriginalSOO M C hb rev R U i j)

theorem subscriptions (hB : M.diagram.B=16) (hm : M.diagram.m=30) (hn : M.count≤30) :
    ∃w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ SubscribedRods M w:=by
  obtain ⟨w,H,B⟩:=minimum_anchors M hB hn
  exact ⟨w,H,fun c two h rev _ _ r side _ u=>originalSOO M H B c h rev r u hB hm two side⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
