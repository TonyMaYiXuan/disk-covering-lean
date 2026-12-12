module

public import DiskCovering.N29.Lower.B16.K10.ThresholdDegrees
meta import DiskCovering.N29.Lower.B16.K10.ThresholdDegrees

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (length sqNorm)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open scoped BigOperators

abbrev Site13 := Fin 13
abbrev PatchFace := Fin 14
def triples : List Nat → List (Finset Site13)
  | a::b::c::rest => {⟨a%13,by omega⟩,⟨b%13,by omega⟩,⟨c%13,by omega⟩} :: triples rest
  | _ => []
def depth (row : Row) := row.tag.foldl max 9 - 9
def siteNode (j : Site13) : Node := ⟨32+j.val,by omega⟩
def pieceNode (k : Nat) (t : PatchFace) : Node := ⟨(68+k+t.val)%96,by omega⟩
def moveBack (k : Nat) (i : Node) : Node := if 42+k≤ i.val then ⟨i.val-k,by omega⟩ else i
def moveLeg (k : Nat) (s : Leg) : Leg := {s with a:=moveBack k s.a, b:=moveBack k s.b}
def surface (k : Nat) (i : Node) : Prop := i.val<42 ∨ (42+k≤ i.val ∧ i.val<68+k)
instance (k : Nat) (i : Node) : Decidable (surface k i) := by unfold surface;infer_instance
def annular (row : Row) : Row := {row with legs := (row.legs.filter (fun s=>decide
  (surface (depth row) s.a ∧ surface (depth row) s.b))).map (moveLeg (depth row))}
def Central (row : Row) (s : Leg) : Prop :=
  ∃ t : PatchFace,t.val < (triples row.tag).length ∧ ∃ j : Site13, j.val < 10+depth row ∧
    j∈(triples row.tag).getD t.val ∅ ∧ s.a = pieceNode (depth row) t ∧ s.b=siteNode j ∧ s.costSq=1
instance (row : Row) (s : Leg) : Decidable (Central row s) := by unfold Central;infer_instance
def supports (row : Row) : Prop := depth row ≤ 3 ∧
  (triples row.tag).length ≤ 14 ∧ ∀ s∈row.legs,(surface (depth row) s.a ∧ surface (depth row) s.b) ∨ Central row s
instance (row : Row) : Decidable (supports row) := by unfold supports;infer_instance
def valid (row : Row) : Bool := (rodsOK (annular row) && allFees row) && decide (supports row)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem all_rows : ∀ b : Block, (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.directory.get b).all (fun row => row.kind != 4 || valid row) = true := by native_decide

theorem row_valid {c : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice} {row : Row} (h : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c=some row) (kind : row.kind=4) :
    valid row=true := by
  have mem := List.mem_of_getElem? h
  have found := List.all_eq_true.mp (all_rows c.block) _ mem
  simpa [kind] using found

noncomputable section
open scoped Classical
variable {g : Shell → Nat} {r : ℝ} {C : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r} {row : Row} {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {f : Bool} {a : Shell}

def points (k : Nat) (z : Node → Point) (p : Site13 → Point) (w : PatchFace → Point) (i : Node) : Point :=
  if h : 42 ≤ i.val ∧ i.val<42+k then p ⟨(i.val-32)%13,by omega⟩
  else if i.val≥68+k then w ⟨(i.val-(68+k))%14,by omega⟩ else z (moveBack k i)
private theorem low {k : Nat} {z : Node → Point} {p : Site13 → Point} {w : PatchFace → Point} {i : Node}
    (range : i.val<42) : points k z p w i = z i := by
  simp [points,moveBack,show ¬42≤ i.val by omega,show ¬68+k≤ i.val by omega,show ¬42+k≤ i.val by omega]
private theorem surf {k : Nat} {z : Node → Point} {p : Site13 → Point} {w : PatchFace → Point} {i : Node}
    (range : surface k i) : points k z p w i = z (moveBack k i) := by
  have a : ¬(42≤ i.val ∧ i.val<42+k) := by rcases range with r|r <;> omega
  have b : ¬68+k≤ i.val := by rcases range with r|r <;> omega
  simp [points,a,b]

set_option maxHeartbeats 500000 in
theorem extend (Z : Frame C (annular row) x f a) {p : Site13 → Point} (trueShell : ∀ j : Shell,
    p (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j)=Z.z (shell j)) (core : ∀ t : PatchFace, t.val < (triples row.tag).length →
    ∃ w : Point,∀ j∈(triples row.tag).getD t.val ∅,sqDist (p j) w ≤ r^2)
    (spec : supports row) : Nonempty (Frame C row x f a) := by
  obtain ⟨bound,size,legs⟩ := spec
  have coords (t : PatchFace) : ∃ w : Point,t.val < (triples row.tag).length →
      ∀ j∈(triples row.tag).getD t.val ∅,sqDist (p j) w ≤ r^2 := by
    by_cases ht : t.val < (triples row.tag).length
    · obtain ⟨w,hw⟩ := core t ht
      exact ⟨w,fun _ => hw⟩
    · exact ⟨(0,0),fun h => (ht h).elim⟩
  choose witness paid using coords
  let k := depth row
  let z := points k Z.z p witness
  have onAnchor (j : Hand) : z (anchor j)=Z.z (anchor j) := low (by exact Nat.lt_trans j.isLt (by decide))
  have onOwner (j : Hand) : z (owner j)=Z.z (owner j) := low (by dsimp [owner];omega)
  have onShell (j : Shell) : z (shell j)=Z.z (shell j) := low (by dsimp [shell];omega)
  have onSite (j : Site13) (hj : j.val<10+k) : z (siteNode j)=p j := by
    by_cases sh : j.val<10
    · let i : Shell := ⟨j.val,sh⟩
      exact (onShell i).trans (trueShell i).symm
    · have hi : 42≤32+j.val ∧ 32+j.val<42+k := by omega
      simp [z,points,siteNode,hi,Nat.mod_eq_of_lt j.isLt]
  have onPiece (t : PatchFace) : z (pieceNode k t)=witness t := by
    have hi : 68+k+t.val<96 := by dsimp [k];omega
    simp [z,points,pieceNode,Nat.mod_eq_of_lt hi,show ¬68+k+t.val<42+k by omega,Nat.mod_eq_of_lt t.isLt]
  refine ⟨⟨⟨z,?_,fun i=>(congrArg sqNorm (onAnchor i)).trans (Z.units i),?_⟩,Z.apexAddress,
    fun i=>(onAnchor i).trans (Z.handAt i),fun i=>(onOwner i).trans (Z.ownerAt i),
    fun j=>(onShell j).trans (Z.shellAt j)⟩⟩
  · intro s hs
    rcases legs s hs with hsuf|⟨t,ht,j,hj,mem,ha,hb,cost⟩
    · have keep : moveLeg k s ∈ (annular row).legs := List.mem_map.mpr
          ⟨s,List.mem_filter.mpr ⟨hs,decide_eq_true hsuf⟩,rfl⟩
      change sqDist (points k Z.z p witness s.a) (points k Z.z p witness s.b) ≤ _
      rw [surf hsuf.1,surf hsuf.2]
      exact Z.rods _ keep
    · have endA : s.a=pieceNode k t := ha
      have endB : s.b=siteNode j := hb
      change sqDist (z s.a) (z s.b) ≤ _
      rw [endA,endB,cost,onPiece t,onSite j hj,sqDist_swap]
      simpa only [Rat.cast_one,one_mul] using paid t ht j mem
  · rw [show z ∘ anchor=Z.z ∘ anchor from funext onAnchor]
    exact Z.winding

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}
theorem excluded (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q) (none : ∀ t∈D.labels.1,¬t⊆positiveOwners d)
    (count : (onBlock D.labels.1 Q).card≤14) (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    {c : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice} (read : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c=some row) (kind : row.kind=4)
    (chart : chartOK W.g x f a row.word=true) (stamp : areaStamp W.g x f a row.word)
    (p : Site13 → Point) (shells : ∀ j : Shell,p (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j)=
      Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (W.drawing.inner (pose x f a j)))
    (core : ∀ t : PatchFace,t.val<(triples row.tag).length →
      ∃ w,∀ j∈(triples row.tag).getD t.val ∅, sqDist (p j) w ≤ r^2) : False := by
  have rules := row_valid read kind
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rules).1
  obtain ⟨Z⟩ := realize W.drawing (annular row) x f a hh.1 chart
  obtain ⟨full⟩ := extend Z (fun j => (shells j).trans (Z.shellAt j).symm) core (of_decide_eq_true (Bool.and_eq_true_iff.mp rules).2)
  apply DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.reject_choice read M.covering.1 cap (⟨full.rods,full.units,full.winding,?_⟩ : Placement row full.z r)
  intro g hg
  have ok := List.all_eq_true.mp hh.2 g hg
  change (isRadial g.1 || isAffine row.word g.1 || isArea row.word g.1) = true at ok
  cases rcase : isRadial g.1 with
  | true => exact radial_paid W full M cap g.1 rcase
  | false =>
    rw [rcase] at ok
    cases acase : isAffine row.word g.1 with
    | true => exact affine_paid W full A Y auto M coarse cap none g.1 acase
    | false =>
      have area : isArea row.word g.1 = true := by simpa [acase] using ok
      exact area_paid W full A Y M cap auto none count identity stamp g.1 area

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch
