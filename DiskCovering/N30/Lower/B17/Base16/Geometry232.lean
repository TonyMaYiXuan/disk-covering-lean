module

public import DiskCovering.N30.Lower.B16.K11.ModelData
meta import DiskCovering.N30.Lower.B16.K11.ModelData
public import DiskCovering.N30.Lower.B16.K12.NineData
meta import DiskCovering.N30.Lower.B16.K12.NineData
public import DiskCovering.N30.Lower.B17.Base16.Geometry219
meta import DiskCovering.N30.Lower.B17.Base16.Geometry219
public import DiskCovering.N30.Lower.B17.Base16.Geometry230
meta import DiskCovering.N30.Lower.B17.Base16.Geometry230
public import DiskCovering.N30.Lower.B17.Base16.Geometry231
meta import DiskCovering.N30.Lower.B17.Base16.Geometry231
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open scoped BigOperators
noncomputable section

abbrev Z:=Fin 14
def shell (i:I) : Z:=Fin.castAdd 3 i
def deep (j:Fin 3) : Z:=Fin.natAdd 11 j

def faceData : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenModelData.facesPayload.decode.getD #[]
def chartData : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenModelData.trianglePayload.decode.getD #[]

def decode (k:Fin 2297) := Finset.univ.image (fun t:Fin 15=>
  let bits:=faceData[15*k.val+t.val]?.getD 0
  Finset.univ.filter (fun j:Z=>bits.toNat.testBit j.val))

def between (s p q i:I) : Fin 3 :=
  if (i-s).val<p.val then 0 else if (i-s).val<q.val then 1 else 2

def central (s p q:I) : Finset (Finset Z) :=
  {{11,12,13},{shell s,11,13},{shell (s+p),11,12},{shell (s+q),12,13}}

def raw (A:Finset I) (s p q:I) (b:Bool) :=
  (((bands A).biUnion (fun u=>ears u b)).image (Finset.image shell)∪
    (bands A).image (fun u=>({shell u.1,shell (u.1+u.2),deep (between s p q u.1)}:Finset Z)))∪central s p q

def code (A:Finset I) (s p q:I) (b:Bool) :=
  let mask:=∑i∈A,2^(i-s).val
  (chartData[(((mask*11+p.val)*11+q.val)*2+if b then 1 else 0)]?.getD 0).toNat

def perm (n:ℕ) (i:Fin 3) : Fin 3 :=
  ((#[0,1,2,0,2,1,1,0,2,1,2,0,2,0,1,2,1,0]:Array (Fin 3))[3*(n%6)+i.val]?.getD 0)

def move (s:I) (n:ℕ) (j:Z) : Z :=
  if h:j.val<11 then
    let i:I:=⟨j.val,h⟩
    shell (s+⟨(n/12)%11, Nat.mod_lt _ (by decide)⟩+(if (n/6)%2=1 then -i else i))
  else deep (perm n ⟨j.val-11, by omega⟩)

def baseOK (A:Finset I) : Prop :=
  (bands A).image Prod.fst=A ∧ ((bands A).filter (fun u=>u.2.val=3)).card≤1

def profile (A:Finset I) (s p q:I) (b:Bool) : Prop :=
  let tally:=fun i:Fin 3=>((raw A s p q b).filter (fun f=>deep i∈f)).card
  s∈A ∧ s+p∈A ∧ s+q∈A ∧ 0<p.val ∧ p.val<q.val ∧
  (∀d:Fin 3,4≤tally d ∧ tally d≤9) ∧
  ((Finset.univ:Finset (Fin 3)).filter (fun j=>tally j=4)).card≤1 ∧
  (∀d:Fin 3,tally d=4 → ((bands A).filter (fun u=>u.2.val=3)).card=0)

instance (A:Finset I) : Decidable (baseOK A):=by unfold baseOK;infer_instance
instance (A:Finset I) (s p q:I) (b:Bool) : Decidable (profile A s p q b):=by unfold profile;infer_instance

def verifies (A:Finset I) (s p q:I) (b:Bool) : Bool :=
  let n:=code A s p q b
  let k:=(n-1)/132
  if h:k<2297 then decide (0<n ∧ (decode ⟨k,h⟩).image (Finset.image (move s (n-1)))=raw A s p q b) else false

def checked (A:Finset I) : Bool :=
  if baseOK A then A.checkAll (fun s=>(Finset.univ:Finset I).checkAll (fun p=>
    (Finset.univ:Finset I).checkAll (fun q=>
      (if profile A s p q false then verifies A s p q false else true) &&
      (if profile A s p q true then verifies A s p q true else true))))
  else true

set_option maxRecDepth 1000000 in
theorem complete : (Finset.univ:Finset I).powerset.checkAll checked=true := by native_decide

/-- The rooted three-fan chart is exactly one of the source-ordered 2297
fifteen-face disks, up to rim dihedral action and a permutation of deeps. -/
theorem «matches» (A:Finset I) (s p q:I) (b:Bool) (base:baseOK A) (valid:profile A s p q b) :
    ∃k:Fin 2297,(decode k).image (Finset.image (move s (code A s p q b-1)))=raw A s p q b := by
  have all:=(Finset.checkAll_eq_true _ _).mp complete A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [checked,ite_eq_left base] at all
  have node:=(Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp all s valid.1)
    p (Finset.mem_univ _)) q (Finset.mem_univ _)
  have pass : verifies A s p q b=true := by
    cases b
    · simpa only [ite_eq_left valid] using (Bool.and_eq_true_iff.mp node).1
    · simpa only [ite_eq_left valid] using (Bool.and_eq_true_iff.mp node).2
  dsimp only [verifies] at pass
  by_cases h : (code A s p q b - 1) / 132 < 2297
  · rw [dite_eq_left h] at pass
    exact ⟨_,(of_decide_eq_true pass).2⟩
  · rw [dite_eq_right h] at pass
    contradiction

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle
noncomputable section

theorem endpoints : ∀u:Band,∀i:I,1≤u.2.val → u.2.val≤3 → u.1=i ∨ u.1+u.2=i →
    owns u i=true ∨ owns u (i-1)=true := by native_decide

theorem two_cuts (U:Finset I) (used:U.Nonempty) (proper:U≠Finset.univ) :
    2≤(boundary U).card := by
  have checked : (Finset.univ:Finset I).powerset.checkAll (fun S=>decide
    (S.Nonempty → S≠Finset.univ → 2≤(boundary S).card))=true := by native_decide
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp checked U (Finset.mem_powerset.mpr (Finset.subset_univ _))) used proper

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=16)
local notation "w" => paint M P T hk C hm hb
local notation "rim" => site M P hk

/-- At a change involving a fixed color, only one of the two incident
nonempty rim bands contains the spoke to that color. -/
theorem unique_flank (i:I) {d:Fin M.diagram.m} (change:¬(w i=d ↔ w (i-1)=d)) :
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.incident M P hk C i d).card≤1 := by
  apply Finset.card_le_one.mpr
  let readBand:=fun j:I=>Classical.choose (unique_owner M P T hk C hm hb j).exists
  have specific (j:I) : owns (band M P hk C (readBand j)) j=true:=Classical.choose_spec (unique_owner M P T hk C hm hb j).exists
  have pick (u:Band) (up:u∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.incident M P hk C i d) :
      (w i=d ∧ u=band M P hk C (readBand i)) ∨ (w (i-1)=d ∧ u=band M P hk C (readBand (i-1))) := by
    obtain ⟨mem,col,ends⟩:=Finset.mem_filter.mp up
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp ((all_bands M P hk C).symm ▸ mem)
    rw [color_at] at col
    have atPos (j:I) (covered:owns (band M P hk C f) j=true) :
        w j=d ∧ band M P hk C f=band M P hk C (readBand j) :=
      ⟨(read M P T hk C hm hb j f covered).trans col,
        congrArg (band M P hk C) ((unique_owner M P T hk C hm hb j).unique covered (specific j))⟩
    rcases endpoints (band M P hk C f) i (C.row f).width.1 (C.row f).width.2 ends with pos|prev
    · exact Or.inl (atPos _ pos)
    · exact Or.inr (atPos _ prev)
  intro u um t tm
  rcases pick u um with ⟨a,eu⟩|⟨b,eu⟩ <;> rcases pick t tm with ⟨c,et⟩|⟨d',et⟩
  · exact eu.trans et.symm
  · exact (change ⟨fun _=>d',fun _=>a⟩).elim
  · exact (change ⟨fun _=>b,fun _=>c⟩).elim
  · exact eu.trans et.symm

variable {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z)

structure Shape (a b c:Fin M.diagram.m) : Prop where
  names : deep={a,b,c}
  ab : VoronoiAdjacent M.diagram.center a b
  bc : VoronoiAdjacent M.diagram.center b c
  ac : ¬VoronoiAdjacent M.diagram.center a c
  distinct : a≠b ∧ a≠c ∧ b≠c

include H in
theorem shape (path:edgeCount D x y z=2) : ∃a b c,Shape M a b c := by
  have order (u v t:Fin M.diagram.m) (e:deep={u,v,t}) (uv:VoronoiAdjacent M.diagram.center u v)
      (vt:VoronoiAdjacent M.diagram.center v t) (ut:¬VoronoiAdjacent M.diagram.center u t)
      (di:u≠v ∧ u≠t ∧ v≠t) : ∃a b c,Shape M a b c:=⟨u,v,t,e,uv,vt,ut,di⟩
  obtain ⟨xy,xz,yz⟩:=H.distinct
  by_cases a:VoronoiAdjacent M.diagram.center x y <;> by_cases b:VoronoiAdjacent M.diagram.center y z <;>
    by_cases c:VoronoiAdjacent M.diagram.center x z <;> simp only [edgeCount,a,b,c,↓reduceIte] at path
  all_goals first
    | exact order x y z H.names a b c ⟨xy,xz,yz⟩
    | exact order y x z (by simpa only [Finset.insert_comm y x] using H.names) a.symm c b ⟨xy.symm,yz,xz⟩
    | exact order x z y (by simpa only [Finset.pair_comm z y] using H.names) c b.symm a ⟨xz,xy,yz.symm⟩
    | omega

variable {a b c:Fin M.diagram.m} (S:Shape M a b c)

include S in
theorem Shape.flip : Shape M c b a := by
  refine ⟨?_,S.bc.symm,S.ab.symm,(fun edge=>S.ac edge.symm),S.distinct.2.2.symm,S.distinct.2.1.symm,S.distinct.1.symm⟩
  rw [S.names];ext u;simp only [Finset.mem_insert,Finset.mem_singleton];tauto

include H S in
theorem leaf_used (path:edgeCount D x y z=2) : ∃i:I,w i=a := by
  have da:a∈deep:=by rw [S.names];simp
  have db:b∈deep:=by rw [S.names];simp
  have dc:c∈deep:=by rw [S.names];simp
  obtain ⟨ports,real⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.port_count M H db dc S.bc
  rw [ite_eq_right (by omega : edgeCount D x y z≠3)] at ports
  obtain ⟨u,hu⟩:=Finset.card_pos.mp (by omega : 0<(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M b c).card)
  obtain ⟨f,eq,_⟩:=real u hu
  have inCore : f∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z := by
    have selection {t:Fin M.diagram.m} (h:t∈deep) : t=x ∨ t=y ∨ t=z:=by
      simpa only [H.names,Finset.mem_insert,Finset.mem_singleton] using h
    have bf:b∈f.val:=eq.symm ▸ by simp
    have cf:c∈f.val:=eq.symm ▸ by simp
    have ne:=S.distinct.2.2
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.edgeFaces,Finset.mem_union,Finset.mem_inter,mem_star]
    rcases selection db with rfl|rfl|rfl <;> rcases selection dc with rfl|rfl|rfl <;> tauto
  apply onto_of_missing M P T hk C hm hb H da
  refine ⟨f,inCore,?_⟩
  rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  rintro (e|e|e)
  · exact S.distinct.1 e
  · exact S.distinct.2.1 e
  · exact (Finset.mem_sdiff.mp da).2 (e.symm ▸ (by classical exact (Finset.mem_filter.mp hu).1))

include H S in
/-- The two endpoints of each leaf fan are precisely its two true shell
ports to the middle deep point. This permits touching leaf fans. -/
theorem leaf (path:edgeCount D x y z=2) : arc (run M P T hk C hm hb a) ∧
    (boundary (run M P T hk C hm hb a)).image rim=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M a b := by
  classical
  let U:=run M P T hk C hm hb a
  have da:a∈deep:=by rw [S.names];simp
  have db:b∈deep:=by rw [S.names];simp
  have mem (i:I) : i∈U ↔ w i=a:=by simp [U,run]
  obtain ⟨i,isA⟩:=leaf_used M P T hk C hm hb H S path
  obtain ⟨j,isC⟩:=leaf_used M P T hk C hm hb H (Shape.flip M S) path
  have used:U.Nonempty:=⟨i,(mem i).mpr isA⟩
  have proper:U≠Finset.univ:=fun e=>S.distinct.2.1 (((mem j).mp (e.symm ▸ Finset.mem_univ j)).symm.trans isC)
  have inj:Function.Injective rim:=fun _ _ e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  have count:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.port_count M H da db S.ab).1
  rw [ite_eq_right (by omega : edgeCount D x y z≠3)] at count
  have sub : (boundary U).image rim⊆DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M a b := by
    intro u input
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp input
    have change:¬(w t=a ↔ w (t-1)=a):=by simpa only [boundary,Finset.mem_filter,Finset.mem_univ,true_and,mem] using ht
    have diff:w t≠w (t-1):=fun eq=>change (by rw [eq])
    obtain ⟨_,next,prev⟩:=transition M P T hk C hm hb t diff
    have some : w t=a ∨ w (t-1)=a:=by by_contra! miss;exact change ⟨fun e=>(miss.1 e).elim,fun e=>(miss.2 e).elim⟩
    have spoke:VoronoiAdjacent M.diagram.center a (rim t):=some.elim (fun e=>e ▸ next) (fun e=>e ▸ prev)
    have both:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.role M P T hk C t da spoke.symm
    have little:=unique_flank M P T hk C hm hb t change
    obtain ⟨d,hd⟩:=Finset.card_pos.mp (by omega : 0<(DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.other M (rim t) a).card)
    obtain ⟨inD,neighbor,other⟩:=Finset.mem_filter.mp hd
    have name:d=b := by
      simp only [S.names,Finset.mem_insert,Finset.mem_singleton] at inD
      rcases inD with e|e|e
      · exact (other.1 e.symm).elim
      · exact e
      · exact (S.ac (e ▸ other)).elim
    exact Finset.mem_filter.mpr ⟨site_mem M P hk t,spoke,name ▸ neighbor.symm⟩
  have short:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,count] at short
  have lower:=two_cuts U used proper
  exact ⟨cyclic U used proper (by omega),Finset.eq_of_subset_of_card_le sub (by rw [count,Finset.card_image_of_injective _ inj];exact lower)⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)

theorem mark_unique {e e' : (((Classification.MinimumStress.original M).val).Face)} {p q a b : Fin (((Classification.MinimumStress.original M).val).m)} (l : Mark (Classification.MinimumStress.original M).val rev e p q a)
    (r : Mark (Classification.MinimumStress.original M).val rev e' p q b) : e=e' ∧ a=b := by
  have eq := directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) e e' _ l.side r.side
  have member : a ∈ e'.val := eq ▸ l.third
  rw [mark_names r,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at member
  exact ⟨eq,(member.resolve_left l.ca).resolve_left l.cb⟩

theorem left_double (G : DoubleFan M R (rev:=rev) hb 3) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) :
    G.right=T.left ∧ G.mid=T.y := by
  have m := LongCells.SixPlain.Strips.Windows.rotate_mark M G.right_mark
  change Mark (Classification.MinimumStress.original M).val rev _ (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 35) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32) G.mid at m
  rw [show 35=LongCells.SixPlain.Strips.Whole.shellNode 3 from rfl,show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shell_name] at m
  exact mark_unique M m T.leftMark

theorem right_double (G : DoubleFan M R (rev:=rev) hb 5) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) :
    G.left=T.right ∧ G.mid=T.z := by
  have m := G.left_mark
  change Mark (Classification.MinimumStress.original M).val rev _ (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36) G.mid at m
  rw [show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,show 36=LongCells.SixPlain.Strips.Whole.shellNode 5 from rfl,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shell_name] at m
  exact mark_unique M m T.rightMark

theorem far_from_flank (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) (neq : T.left≠T.right) :
    LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 35 ∉ T.right.val ∧ LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36 ∉ T.left.val := by
  have l : Mark (Classification.MinimumStress.original M).val rev T.left (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 35) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32) T.y := by
    simpa only [show 35=LongCells.SixPlain.Strips.Whole.shellNode 3 from rfl, show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] using T.leftMark
  have r : Mark (Classification.MinimumStress.original M).val rev T.right (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36) T.z := by
    simpa only [show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl, show 36=LongCells.SixPlain.Strips.Whole.shellNode 5 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] using T.rightMark
  have size := R.size
  have diff (a b : ℕ) (ha : a<R.K) (hb' : b<R.K) (ne : a≠b) :
      LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a) ≠ LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle b) := by
    simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name]
    exact LongCells.SixPlain.Strips.Inside.slot_apart M R ha hb' ne
  have a : LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 35 ≠ LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32 := diff 3 4 (by omega) (by omega) (by decide)
  have b : LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 35 ≠ LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36 := diff 3 5 (by omega) (by omega) (by decide)
  have c : LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36 ≠ LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32 := diff 5 4 (by omega) (by omega) (by decide)
  constructor
  · intro seen
    rw [mark_names r,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at seen
    have eq := (seen.resolve_left a).resolve_left b
    have m := LongCells.SixPlain.Strips.Windows.rotate_mark M (LongCells.SixPlain.Strips.Windows.rotate_mark M r)
    rw [← eq] at m
    exact neq (mark_unique M l m).1
  · intro seen
    rw [mark_names l,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at seen
    have eq := (seen.resolve_left b.symm).resolve_left c
    have m := LongCells.SixPlain.Strips.Windows.rotate_mark M l
    rw [← eq] at m
    exact neq (mark_unique M m r).1

theorem complement_of_value (hk : R.K=11) (z : Site→Point)
    (collar : ∀ u : Site, u.val<70 → z u=LongCells.SixPlain.Strips.Whole.points M R K hb u)
    (hn : (((Classification.MinimumStress.original M).val).m)=30) (ts : List Tri) (fs : Finset (((Classification.MinimumStress.original M).val).Face))
    (value : valuation z (ts.flatMap triangle)=8*∑ f∈fs,B15.PositiveCells.OriginalRows.originalArea M f)
    (safe : fs ⊆ Finset.univ \ collarSet R) (rate : ℚ)
    (amount : (∑ f∈(Finset.univ \ collarSet R) \ fs,B15.PositiveCells.OriginalRows.originalArea M f)≤(rate:ℝ)*(optimalRadius M.count)^2) :
    Fits z (optimalRadius M.count) (LongCells.SixPlain.Strips.Eleven.Supplement.FaceBill.charge ⟨true,ts,rate⟩) := by
  have pub : LongCells.SixPlain.Strips.Inside.publicForm (LongCells.SixPlain.Strips.Whole.shellForm 11) = true := by decide +kernel
  have whole : valuation z (LongCells.SixPlain.Strips.Whole.shellForm 11)=4*∑s,shellCross M R s := by
    rw [LongCells.SixPlain.Strips.Inside.copy_form collar pub,←hk]
    exact LongCells.SixPlain.Strips.Whole.shell_value M R K hb
  have entire := (inner_ledger M R hb hn).1
  have split := Finset.sum_sdiff safe (f:=B15.PositiveCells.OriginalRows.originalArea M)
  simp only [Fits,LongCells.SixPlain.Strips.Eleven.Supplement.FaceBill.charge,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  dsimp only [valuation] at whole value ⊢
  rw [value_append,neg,value_scale,whole,value]
  push_cast
  linarith only [entire,split,amount]

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenContour
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Separator.SmallSide DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.FourCensus (graphAt)
open scoped BigOperators
open DiskCovering.N30.Lower.B17.Base16.B16.TenLocal (sites)
abbrev I := Fin 10
abbrev J := Fin 4

def length : DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind→ℕ
  | .diamond=>4 | .paw=>5 | .path=>6 | .claw=>6

private theorem counts : ∀t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind,
    (∑e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t,(2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared t e.1 e.2).card))=length t := by decide +kernel

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable {t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind} {v:J ↪ Fin M.diagram.m} {C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk} {flip:DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10→Bool}
variable (H:DiskCovering.N30.Lower.B17.Base16.B16.TenTable.Table M P hk t v C flip)

def stations (v:J ↪ Fin M.diagram.m) (e:J×J) := Finset.univ.filter (fun s:I=>e.1∈sites M P hk v s ∧ e.2∈sites M P hk v s)
def steps (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (v:J ↪ Fin M.diagram.m) (s:I) := (DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t).filter (fun e=>e.1∈sites M P hk v s ∧ e.2∈sites M P hk v s)

include T in
theorem same (v:J ↪ Fin M.diagram.m) (e:J×J) : (stations M P hk v e).image (site M P hk)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (v e.1) (v e.2) := by
  classical
  ext y
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨a,b⟩:=(Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨site_mem M P hk _,(Finset.mem_filter.mp a).2.symm,(Finset.mem_filter.mp b).2.symm⟩
  · intro h
    obtain ⟨sh,a,b⟩:=Finset.mem_filter.mp h
    have inside:y∈originalBlock M.root:=T.full.symm ▸ (Finset.mem_filter.mp sh).1
    obtain ⟨s,_,se⟩:=Finset.mem_image.mp (P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨inside,sh⟩)
    let u:=s.cast hk
    have rep:site M P hk u=y:=(congrArg P.vertex (show u.cast hk.symm=s from Fin.ext rfl)).trans se
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,rep.symm ▸ a.symm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rep.symm ▸ b.symm⟩⟩,rep⟩

include T H in
theorem edge_count (e:J×J) (he:e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t) :
    (stations M P hk v e).card=2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared t e.1 e.2).card := by
  have n:=H.ports e.1 e.2 (Finset.mem_filter.mp he).2.2
  have inj:Function.Injective (site M P hk):=fun i j eq=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective eq))
  rw [←same M P T hk v e,Finset.card_image_of_injective _ inj] at n
  omega

include T H in
/-- The ten true shell fans traverse exactly four, five, or six deep
edges, with the exact original shell multiplicity at every named edge. -/
theorem budget : (∑s:I,(steps M P hk t v s).card)=length t := by
  calc
    _ = ∑e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t,(stations M P hk v e).card := by
      simp only [steps,stations,Finset.card_filter];rw [Finset.sum_comm]
    _ = ∑e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t,(2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared t e.1 e.2).card) :=
      Finset.sum_congr rfl (edge_count M P T hk H)
    _ = length t:=counts t

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenContour
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_sq length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.FourStar
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B16.TwoFiveStars DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.OwnerAreaBudget
open scoped BigOperators
noncomputable section

variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r)

theorem comm (a b : Fin D.m) : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D a b=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D b a := by
  unfold DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq
  rw [length_vsub_swap (D.center a) (D.center b)]

def rod (x : Fin D.m) (f : D.Face) := ∑a∈f.val.erase x,∑b∈f.val.erase x,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D a b/2

theorem named {x a b : Fin D.m} {f : D.Face} (ids : f.val={x,a,b}) (xa : x≠a) (xb : x≠b) (ab : a≠b) :
    rod D x f=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D a b := by
  have self (u : Fin D.m) : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D u u=0 := by
    simp [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq,length,vsub,sqNorm]
  simp [rod,ids,xa,xb,ab,self,comm D b a]

/-- In upper-radius units the four original incident areas are at most a
quarter of the sum of their four opposite squared rods, in arbitrary order. -/
theorem physical {x : Fin D.m} (xd : x∉unitBoundaryCells D.center) (degree : (neighbors D.center x).card=4) :
    (∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x,area f upperRadius)≤(1/4:ℝ)*∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x,rod D x f := by
  obtain ⟨C⟩:=exists_ring D xd degree
  have diff (i : Fin 4) : i≠i+1 := (by decide : ∀j:Fin 4,j≠j+1) i
  have eq (i : Fin 4) : rod D x (inner C i)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (C.p i) (C.p (i+1)) :=
    named D rfl (C.neighbor i).1 (C.neighbor _).1 (C.inj.ne (diff i))
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have each (i : Fin 4) : (2*upperRadius^2)*area (inner C i) upperRadius=
      orient (D.center x) (D.center (C.p i)) (D.center (C.p (i+1))) := by
    rw [named_area (show x∈(inner C i).val by simp [Classification.FourStar.inner]) ((index_mem C i i).mpr (Or.inl rfl))
      ((index_mem C i _).mpr (Or.inr rfl)) (C.neighbor i).1 (C.neighbor _).1 (C.inj.ne (diff i)),abs_of_pos (C.positive i)]
    field_simp [ur.ne']
  have sq (a b : Fin D.m) : upperRadius^2*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D a b=sqDist (D.center a) (D.center b) := by
    unfold DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq
    rw [div_pow,length_sq]
    change upperRadius^2*(sqDist (D.center a) (D.center b)/upperRadius^2)=_
    field_simp [ur.ne']
  have q:=quadrilateral (fun i=>D.center (C.p i)) (D.center x)
  simp_rw [←each,←sq] at q
  rw [←Finset.mul_sum,←Finset.mul_sum] at q
  rw [←full C xd degree,Finset.sum_image (inner_injective C).injOn,Finset.sum_image (inner_injective C).injOn]
  simp_rw [eq]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos ur)).mp (by linarith only [q])

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue
open scoped BigOperators
noncomputable section

abbrev Mdl := Fin 76
abbrev V := Fin 26
abbrev R := Fin 26
abbrev Edge := V×V

def data := DiskCovering.N30.Lower.B16.K12.TwelveNineData.rows.decode.getD #[]
def lookup := DiskCovering.N30.Lower.B16.K12.TwelveNineData.index.decode.getD #[]
def enc (m : Mdl) (i : R) := (data[26*m.val+i.val]?.getD 0).toNat
def corners (m : Mdl) (i : R) : V×V×V :=
  let k:=enc m i
  (⟨k%26,Nat.mod_lt _ (by decide)⟩,⟨(k/26)%26,Nat.mod_lt _ (by decide)⟩,⟨(k/676)%26,Nat.mod_lt _ (by decide)⟩)
def fset (m : Mdl) (i : R) :=
  let t:=corners m i;({t.1,t.2.1,t.2.2}:Finset V)
def embed (i : Z) : V := Fin.castAdd 12 i
def orig (m : Mdl) := (Finset.univ : Finset (Fin 14)).image (fun i=>fset m (embed i))
def rim (j : I) : V := ⟨14+j.val,by omega⟩
def charge (m : Mdl) (i : R) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.Fee :=
  DiskCovering.N30.Lower.B16.K12.TwelveNineData.charges[(enc m i)/17576]?.getD ⟨0,0,0,0,0,0⟩
def edge := DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.edge
def dx (m : Mdl) := (DiskCovering.N30.Lower.B16.K12.TwelveNineData.depths[m.val]?.getD (0,0)).1
def dy (m : Mdl) := (DiskCovering.N30.Lower.B16.K12.TwelveNineData.depths[m.val]?.getD (0,0)).2
def shift (m : Mdl) (i : R) := DiskCovering.N30.Lower.B16.K12.TwelveNineData.shifts[(enc m i)/17576]?.getD 0
def role (m : Mdl) (j:V) : ℚ := if j=12 then dx m else if j=13 then dy m else if 14≤j.val then -0.664 else 0

def coeff (m : Mdl) (i : R) (e : Edge) : ℚ :=
  let t:=corners m i;let w:=charge m i
  (if e=edge t.2.2 t.2.1 then w.x else 0)+(if e=edge t.1 t.2.2 then w.y else 0)+
    (if e=edge t.2.1 t.1 then w.z else 0)

set_option maxRecDepth 100000 in
theorem coefficients : ∀m:Mdl,∀e:Edge,
    (∑i:R,coeff m i e)=0 := by native_decide

def localRows (m : Mdl) : Prop :=
  (∀i:R,(fset m i).card=3) ∧
  (∀j:I,fset m (rim j)={rim j,embed (shell j),embed (shell (j+1))}) ∧
  (∀i:R,(fset m i).filter (fun v=>14≤v.val)=(if 14 ≤ i.val then {i} else ∅)) ∧
  (∀i:R,(charge m i).a≤0 ∧ (charge m i).b≤0 ∧ 0≤(charge m i).cap ∧
    (charge m i).a+shift m i=role m (corners m i).1 ∧
    (charge m i).b+shift m i=role m (corners m i).2.1 ∧ shift m i=role m (corners m i).2.2) ∧
  0≤(∑i:R,shift m i)-2*(dx m+dy m) ∧
  (∑i:R,(charge m i).cap)+(3141593/1000000)*((∑i:R,shift m i)-2*(dx m+dy m))<24.314
instance (m : Mdl) : Decidable (localRows m) := by unfold localRows;infer_instance

theorem verified : ∀m:Mdl,localRows m := by native_decide

set_option maxRecDepth 100000 in
theorem allScalar : DiskCovering.N30.Lower.B16.K12.TwelveNineData.charges.all (fun w=>
    DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.tree w 32 true 0 3.1416 0 3.1416)=true := by native_decide

private theorem inData : ∀m:Mdl,∀i:R, (enc m i)/17576<DiskCovering.N30.Lower.B16.K12.TwelveNineData.charges.size := by native_decide

theorem scalar (m : Mdl) (i : R) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.tree (charge m i) 32 true 0 3.1416 0 3.1416=true := by
  have h:=inData m i
  have q:=Array.all_eq_true.mp allScalar ((enc m i)/17576) h
  simpa [charge,h] using q

def product (m : Mdl) (i : R) (d : Edge→ℝ) : ℝ :=
  let t:=corners m i;let w:=charge m i
  (w.x:ℝ)*d (edge t.2.2 t.2.1)+(w.y:ℝ)*d (edge t.1 t.2.2)+(w.z:ℝ)*d (edge t.2.1 t.1)

theorem cancel (m : Mdl) (d : Edge→ℝ) : (∑i:R,product m i d)=0 := by
  have one (i : R) : (∑e:Edge,(coeff m i e:ℝ)*d e)=product m i d := by
    simp only [coeff,product,Rat.cast_add,apply_ite (Rat.cast (K:=ℝ)),Rat.cast_zero,add_mul,
      ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  have other (e : Edge) : (∑i:R,(coeff m i e:ℝ))=0 := by
    simpa only [Rat.cast_sum,Rat.cast_zero] using congrArg (Rat.cast (K:=ℝ)) (coefficients m e)
  simp_rw [←one]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,other,zero_mul,Finset.sum_const_zero]

abbrev shifted := DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.shifted

def nineOK (A X : Finset I) (B : Finset Band) : Prop :=
  1≤12-A.card ∧ 12-A.card≤2 ∧ B.image Prod.fst=A ∧ (B.filter (fun s=>s.2.val=3)).card≤1 ∧
    (∀b∈B,∀t:I,owns b t=true → (t∈X ↔ b.1∈X)) ∧
    ((B.filter (fun b=>b.1∈X)).card=7 ∨ (B.filter (fun b=>b.1∉X)).card=7)

instance (A X : Finset I) (B : Finset Band) : Decidable (nineOK A X B) := by unfold nineOK;infer_instance

def flips (A : Finset I) (s l : I) := decide (((bands A).filter (fun b=>b.1∈sample s l)).card=7)
def origin (A : Finset I) (s l : I) := if flips A s l then s+l else s
def idCode (A : Finset I) (s l : I) (f : Bool) :=
  let mask:=∑j∈A,2^(j-origin A s l).val
  (lookup[2*mask+(if f then 1 else 0)]?.getD 0).toNat

def chartOK (A : Finset I) (s l : I) (f : Bool) : Bool :=
  let k:=idCode A s l f
  let idx:=k-1
  if h : idx<76 then decide (0<k ∧ orig ⟨idx,h⟩=
    (raw A (sample s l) (fun _=>f)).image (Finset.image (fun j=>embed (shifted (-origin A s l) (flips A s l) j))))
  else false

def domainCheck (A : Finset I) : Bool := (Finset.univ : Finset I).checkAll (fun s=>(Finset.univ : Finset I).checkAll
  (fun l=>if nineOK A (sample s l) (bands A) then chartOK A s l false && chartOK A s l true else true))

set_option maxRecDepth 1000000 in
theorem total : (Finset.univ:Finset I).powerset.checkAll domainCheck=true := by native_decide

theorem chart (A : Finset I) (s l : I) (f : Bool) (ok : nineOK A (sample s l) (bands A)) :
    ∃m:Mdl,orig m=(raw A (sample s l) (fun _=>f)).image
      (Finset.image (fun j=>embed (shifted (-origin A s l) (flips A s l) j))) := by
  have all:=(Finset.checkAll_eq_true _ _).mp total A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  change (Finset.univ:Finset I).checkAll _=true at all
  have both:=(Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp all s (Finset.mem_univ _)) l (Finset.mem_univ _)
  rw [ite_eq_left ok,Bool.and_eq_true] at both
  have h : chartOK A s l f=true := by cases f;exact both.1;exact both.2
  dsimp only [chartOK] at h
  by_cases hh : idCode A s l f - 1 < 76
  · rw [dite_eq_left hh] at h
    exact ⟨_,(of_decide_eq_true h).2⟩
  · rw [dite_eq_right hh] at h
    contradiction

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels
end
