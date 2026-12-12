module

public import DiskCovering.N30.Lower.B17.Base16.Geometry150
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open Classification.B17Profile.Outer.SeventeenProfile B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable (R : Ring D a x) {s : Fin R.K} {k : ℕ} (V : Five R s k)

def faces := [V.middle 0,V.middle 1,V.middle 2,tipFace R (previous R s),tipFace R s]

theorem mark_names {rev : Bool} {e : D.Face} {p q u : Fin D.m} (h : Mark D rev e p q u) : e.val={p,q,u}:=by
  have edge:=h.side
  cases rev
  · obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners D.normalizedCover e edge
    exact face_vertices_of_three D.normalizedCover e ab h.ca.symm h.cb.symm af bf h.third
  · obtain ⟨_,_,bf,af,ba,_⟩:=directed_edge_owners D.normalizedCover e edge
    exact face_vertices_of_three D.normalizedCover e ba.symm h.ca.symm h.cb.symm af bf h.third

theorem reads_owner {e : D.Face} (he : e∈faces R V) {j : Fin D.B} (has : D.boundary.owner j∈e.val) :
    ∃h : ℕ,h≤3 ∧ j=path D a (k+h):=by
  have center (u : Fin 3) (eq : e=V.middle u) : ∃h : ℕ,h≤3 ∧ j=path D a (k+h):=by
    rw [eq,mark_names (V.fronts u),Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at has
    rcases has with one|two|bad
    · exact ⟨u.val,by have :=u.isLt;omega,D.boundary.owner_injective one⟩
    · exact ⟨u.val+1,by have :=u.isLt;omega,by rw [←Nat.add_assoc];exact D.boundary.owner_injective two⟩
    · exact ((off_owner R s j).symm bad).elim
  change e∈[V.middle 0,V.middle 1,V.middle 2,tipFace R (previous R s),tipFace R s] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|rfl|rfl
  · exact center 0 h
  · exact center 1 h
  · exact center 2 h
  · rw [mark_names V.left,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at has
    exact ⟨0,by decide,by
      rw [Nat.add_zero]
      exact D.boundary.owner_injective
        (has.resolve_right (fun e=>e.elim (off_owner R s j).symm (off_owner R (previous R s) j).symm))⟩
  · rw [mark_names V.right,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at has
    exact ⟨3,le_rfl,D.boundary.owner_injective ((has.resolve_left (off_owner R s j).symm).resolve_right
      (off_owner R (following R s) j).symm)⟩

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} (F : Double.PairedTen.Six M C six P f g)

include F in
theorem in_five {e : (((Classification.MinimumStress.original M).val).Face)} (mem : e∈Double.PairedTen.five (Classification.MinimumStress.original M).val P f g) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) :
    ∃b : ℕ,b<4 ∧ ownAt (Classification.MinimumStress.original M).val (((Classification.MinimumStress.original M).val).boundary.next C.first) b∈e.val:=by
  have shell (u : (((Classification.MinimumStress.original M).val).Face)) (m : Double.PairedTen.Incident (Classification.MinimumStress.original M).val P u) : ∃b : ℕ,b<4 ∧ ownAt (Classification.MinimumStress.original M).val (((Classification.MinimumStress.original M).val).boundary.next C.first) b∈u.val:=by
    obtain ⟨z,seen,hit⟩:=m.outer
    obtain ⟨j,small,eq⟩:=Finset.mem_image.mp seen
    exact ⟨j,Finset.mem_range.mp small,by rw [ownAt,eq];exact hit⟩
  simp only [Double.PairedTen.five,Finset.mem_insert] at mem
  rcases mem with rfl|rfl|cap
  · exact shell _ F.fmark
  · exact shell _ F.gmark
  · obtain ⟨u,member,names⟩:=(fill.complete e).mp cap
    have pick : ∀i : Fin 7,i∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.chart 0 → ∃v : Fin 5,v.val<4 ∧ v∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.vertices i:=by decide +kernel
    obtain ⟨b,small,hit⟩:=pick u member
    refine ⟨b.val,small,names.symm ▸ ?_⟩
    have h : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name (Classification.MinimumStress.original M).val P b∈(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.vertices u).image (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name (Classification.MinimumStress.original M).val P):=Finset.mem_image.mpr ⟨b,hit,rfl⟩
    change ownAt (Classification.MinimumStress.original M).val (((Classification.MinimumStress.original M).val).boundary.next C.first) b.val∈(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.vertices u).image (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name (Classification.MinimumStress.original M).val P)
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name,ite_eq_right (by omega : b.val≠4),ownAt] using
      (h : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name (Classification.MinimumStress.original M).val P b∈(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.vertices u).image (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name (Classification.MinimumStress.original M).val P))

include F in
theorem separate (hb : (((Classification.MinimumStress.original M).val).B)=16) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) (R : Ring (Classification.MinimumStress.original M).val (((Classification.MinimumStress.original M).val).boundary.next C.first) P.middle)
    {s : Fin R.K} {k : ℕ} (V : Five R s k) (lo : 4≤k) (hi : k≤12) :
    Disjoint (Double.PairedTen.five (Classification.MinimumStress.original M).val P f g) (faces R V).toFinset:=by
  apply Finset.disjoint_left.mpr
  intro e first second
  obtain ⟨b,small,has⟩:=in_five M F first fill
  obtain ⟨t,short,eq⟩:=reads_owner R V (List.mem_toFinset.mp second) has
  have lt₁ : b<16:=by omega
  have lt₂ : k+t<16:=by omega
  have collision:=path_injOn (Classification.MinimumStress.original M).val (((Classification.MinimumStress.original M).val).boundary.next C.first) (k:=16) hb.ge (Finset.mem_range.mpr lt₁) (Finset.mem_range.mpr lt₂) eq
  omega

def FarFans (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (_F : Double.PairedTen.Six M C six B f g) (R : Ring (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) B.middle),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val B 0 ∧ ∀s : Fin R.K,s≠R.mark → R.count s=3 → ∃k,
      3≤k ∧ k≤13 ∧ R.base s=path (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) k ∧ (k=3 ∨ k=13 ∨
      ∃ V : Five R s k,Disjoint (Double.PairedTen.five (Classification.MinimumStress.original M).val B f g) (faces R V).toFinset ∧
        (Double.PairedTen.five (Classification.MinimumStress.original M).val B f g∪(faces R V).toFinset).card=10 ∧ (Finset.univ\(Double.PairedTen.five (Classification.MinimumStress.original M).val B f g∪(faces R V).toFinset)).card=32)

theorem far (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    FarFans M w:=by
  intro C six two
  obtain ⟨B,f,g,F,fill,R,_,all⟩:=actual_fans M hn hb S A C six two
  refine ⟨B,f,g,F,R,fill,?_⟩
  intro s diff three
  obtain ⟨k,lo,hi,tag,⟨V⟩⟩:=all s diff three
  refine ⟨k,lo,hi,tag,?_⟩
  by_cases left : k=3
  · exact Or.inl left
  by_cases right : k=13
  · exact Or.inr (Or.inl right)
  have size : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hb
  have apart:=separate M F size fill R V (by omega) (by omega)
  have n : (((Classification.MinimumStress.original M).val).m)=30:=M.trace_initial.symm ▸ hn
  have all:=(diagram_faces (Classification.MinimumStress.original M).val).2
  have sc : (faces R V).toFinset.card=5:=List.toFinset_card_of_nodup V.nodup
  have ten : (Double.PairedTen.five (Classification.MinimumStress.original M).val B f g∪(faces R V).toFinset).card=10:=by
    rw [Finset.card_union_of_disjoint apart,sc,Double.PairedTen.five_eq M F fill size]
  have total : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42:=by have h:Fintype.card (((Classification.MinimumStress.original M).val).Face)=(((Classification.MinimumStress.original M).val).faces.card):=Fintype.card_coe _;omega
  exact Or.inr (Or.inr ⟨V,apart,ten,by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,total,ten]⟩)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "r" => optimalRadius M.count
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)
local notation "s" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z

def ownerPoint (rev : Bool) (i : Fin M.diagram.B) := placed M rev (originalSite M (O D i))
def pinPoint (rev : Bool) (i : Fin M.diagram.B) := reflect rev (originalPin M (switch M i))

theorem root_marks (few : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1) :
    Mark D false (face D s) (O D s) (O D (N D s)) (O D (N D (N D s))) ∧
    Mark D false (atom M P full Z.root Z.seam) (O D s) (O D (N D (N D s))) (P.vertex Z.root) := by
  have ends:=boundary_labels D (N D s)
  have hsame : face D (N D s)=face D s:=Z.cap.same
  rw [hsame] at ends
  have outer : Mark D false (face D s) (O D s) (O D (N D s)) (O D (N D (N D s))) :=
    ⟨directed D s,ends.2.1,Z.cap.distinct.symm,ends.2.2.symm⟩
  have begin : Classification.EighteenFan.OuterPairs.left M P full Z.root Z.seam=s := serial_at M P full few Z.root Z.seam.val Z.seam.isLt.le
  have inside:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem Z.root)).1
  have away (i : Fin M.diagram.B) : P.vertex Z.root≠O D i :=
    fun e=>mem_interiorSites.mp inside (e ▸ M.diagram.boundary.owner_boundary i)
  obtain ⟨labels,_,edge⟩:=atom_incidence M P full Z.root Z.seam
  rcases jump_shape M P full few Z.root Z.seam with ⟨one,_⟩|⟨_,advance,_⟩
  · have skip:=Z.skip
    omega
  · rw [advance,begin] at edge
    exact ⟨outer,edge,by rw [labels];simp,away _,away _⟩

private theorem relabelLeg {n : ℕ} {A B : RadialStrictVoronoiCover n radius} (eq : A=B)
    {f : A.Face} {t : Fin A.B} {z : Fin A.m}
    (a : O A t∈f.val) (b : O A (N A t)∈f.val) (c : z∈f.val) (xa : z≠O A t) (xb : z≠O A (N A t)) :
    let u : Fin B.B:=eq ▸ t
    let y : Fin B.m:=eq ▸ z
    let g : B.Face:=eq ▸ f
    O B u∈g.val ∧ O B (N B u)∈g.val ∧ y∈g.val ∧ y≠O B u ∧ y≠O B (N B u) ∧
      O B u=(eq ▸ O A t) ∧ O B (N B u)=(eq ▸ O A (N A t)) := by subst B;exact ⟨a,b,c,xa,xb,rfl,rfl⟩

def Mirror (x a b p : Point) := sqDist x (a.1+b.1-p.1,a.2+b.2-p.2)≤r^2

theorem root_rods {w : Leg (original M).val→ℝ} (hb : (((original M).val).B)=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (empty : originalRuns M w=∅) (rev : Bool) :
    Mirror M (ownerPoint M rev (N D (N D s))) (ownerPoint M rev s) (ownerPoint M rev (N D s)) (pinPoint M rev s) ∧
    Mirror M (ownerPoint M rev s) (ownerPoint M rev (N D s)) (ownerPoint M rev (N D (N D s))) (pinPoint M rev (N D s)) := by
  have cap (t : Fin M.diagram.B) (z : Fin M.diagram.m) (a : O D t∈(face D s).val) (b : O D (N D t)∈(face D s).val)
      (c : z∈(face D s).val) (xa : z≠O D t) (xb : z≠O D (N D t)) :
      Mirror M (placed M rev (originalSite M z)) (ownerPoint M rev t) (ownerPoint M rev (N D t)) (pinPoint M rev t) := by
    obtain ⟨l,h,mem,x,y,tl,th⟩:=relabelLeg M.trace_initial.symm a b c xa xb
    have out:=loaded_rod M hb S A (switch M t) (all_loaded M S A empty _) (originalFace M (face D s))
      (originalSite M z) l h mem x y rev
    have tl' : O (original M).val (M.trace_initial.symm ▸ t)=originalSite M (O D t):=tl
    have th' : O (original M).val (N (original M).val (M.trace_initial.symm ▸ t))=originalSite M (O D (N D t)):=th
    change Mirror M (placed M rev (originalSite M z)) (placed M rev (O (original M).val (M.trace_initial.symm ▸ t)))
      (placed M rev (O (original M).val (N (original M).val (M.trace_initial.symm ▸ t)))) (pinPoint M rev t) at out
    rw [tl',th'] at out
    exact out
  have first:=boundary_labels D s
  have second:=boundary_labels D (N D s)
  have hsame : face D (N D s)=face D s:=Z.cap.same
  rw [hsame] at second
  exact ⟨cap s _ first.1 first.2.1 second.2.1 Z.cap.distinct.symm second.2.2.symm,
    cap (N D s) _ second.1 second.2.1 first.1 first.2.2 Z.cap.distinct⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
end
