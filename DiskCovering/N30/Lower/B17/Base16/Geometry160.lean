module

public import DiskCovering.N30.Lower.B17.Base16.Geometry127
public import DiskCovering.N30.Lower.B17.Base16.Geometry159
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)
abbrev RunPort := (s : Fin R.K) × Fin (R.count s)
abbrev FaceRole := RunPort R ⊕ Fin R.K
def fanFace (s : Fin R.K) (j : Fin (R.count s)) : D.Face:=Classical.choose (R.soo s j.val j.isLt)
def sourceFace : FaceRole R→D.Face:=Sum.elim (fun u=>fanFace R u.1 u.2) (tipFace R)

theorem fan_oriented (s : Fin R.K) (j : Fin (R.count s)) :
    Mark D false (fanFace R s j) (ownAt D (R.base s) j.val) (ownAt D (R.base s) (j.val+1)) (R.shell s):=by
  obtain ⟨lab,dir⟩:=Classical.choose_spec (R.soo s j.val j.isLt)
  exact ⟨dir,by change _ ∈ (Classical.choose (R.soo s j.val j.isLt)).val; rw [lab];simp,off_owner R s _,off_owner R s _⟩

theorem fan_tags (s : Fin R.K) (j : Fin (R.count s)) :
    (fanFace R s j).val={ownAt D (R.base s) j.val,ownAt D (R.base s) (j.val+1),R.shell s}:=mark_names (fan_oriented R s j)

theorem tip_inj : Function.Injective (tipFace R):=by
  intro s t same
  by_contra ne
  have pick {u b : Fin R.K} (h : tipFace R u=tipFace R b) (neq : u≠b) : u=following R b:=by
    have m : R.shell u∈(tipFace R u).val:=by rw [tip_tags];simp
    rw [h,tip_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at m
    exact R.shell.injective ((m.resolve_left (fun eq=>neq (R.shell.injective eq))).resolve_right (off_owner R u _))
  have p:=pick same ne
  have q:=pick same.symm (fun h=>ne h.symm)
  have side (u : Fin R.K) : (R.shell (following R u),R.shell u)∈directedEdges (positiveTriangle (tipFace R u)):=
    (Classical.choose_spec (R.sso u)).2
  have l:=side s
  have r:=side t
  rw [←q,same] at l
  rw [←p] at r
  exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover _ l r

theorem fan_inj (hb : D.B=16) : Function.Injective (fun u : RunPort R=>fanFace R u.1 u.2):=by
  rintro ⟨s,i⟩ ⟨t,j⟩ eq
  change fanFace R s i=fanFace R t j at eq
  have sh : R.shell s∈(fanFace R s i).val:=(fan_oriented R s i).third
  rw [eq,fan_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at sh
  have sites : s=t:=R.shell.injective ((sh.resolve_left (off_owner R s _)).resolve_left (off_owner R s _))
  subst t
  have ids {u v : ℕ} (lu : u<16) (lv : v<16) (h : ownAt D (R.base s) u=ownAt D (R.base s) v) : u=v:=
    path_injOn D (R.base s) hb.ge (Finset.mem_range.mpr lu) (Finset.mem_range.mpr lv) (D.boundary.owner_injective h)
  have whereAt (l t : Fin (R.count s)) (same : fanFace R s l=fanFace R s t) : l.val=t.val ∨ l.val=t.val+1:=by
    have low:=R.width s
    have b:=l.isLt;have c:=t.isLt
    have hit : ownAt D (R.base s) l.val∈(fanFace R s l).val:=by rw [fan_tags];simp
    rw [same,fan_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hit
    exact hit.elim (fun k=>Or.inl (ids (by omega) (by omega) k)) (fun k=>Or.inr
      (ids (by omega) (by omega) (k.resolve_right (off_owner R s _).symm)))
  have l:=whereAt i j eq
  have r:=whereAt j i eq.symm
  have slots : i=j:=Fin.ext (by omega)
  subst j
  rfl

theorem distinct_kinds (u : RunPort R) (s : Fin R.K) : fanFace R u.1 u.2≠tipFace R s:=by
  intro eq
  have H:=fan_oriented R u.1 u.2
  obtain ⟨_,_,left,right,apart,_⟩:=directed_edge_owners D.normalizedCover _ H.side
  have one {j : Fin D.B} (m : D.boundary.owner j∈(fanFace R u.1 u.2).val) :
      D.boundary.owner j=D.boundary.owner (R.base (following R s)):=by
    rw [eq,tip_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at m
    exact (m.resolve_left (off_owner R s _).symm).resolve_left (off_owner R (following R s) _).symm
  exact apart ((one left).trans (one right).symm)

theorem source_inj (hb : D.B=16) : Function.Injective (sourceFace R):=by
  intro i j h
  cases i with
  | inl i=>cases j with
    | inl j=>exact congrArg Sum.inl (fan_inj R hb h)
    | inr j=>exact (distinct_kinds R i j h).elim
  | inr i=>cases j with
    | inl j=>exact (distinct_kinds R j i h.symm).elim
    | inr j=>exact congrArg Sum.inr (tip_inj R h)

def collarSet : Finset D.Face:=Finset.univ.image (sourceFace R)
theorem collar_size (hb : D.B=16) : (collarSet R).card=16+R.K:=by
  rw [collarSet,Finset.card_image_of_injective _ (source_inj R hb),Finset.card_univ]
  simp [FaceRole,RunPort,Fintype.card_sigma,R.mass]

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
def OriginalCollar (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (_F : Double.PairedTen.Six M C h B f g) (R : Ring (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) B.middle),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val B 0 ∧ Far.atEnds R ∧ Far.zeroArms R ∧ Function.Injective (sourceFace R) ∧
      (collarSet R).card=16+R.K ∧ (Finset.univ\collarSet R).card=26-R.K

theorem original_collar (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    OriginalCollar M w:=by
  intro C six two
  obtain ⟨B,f,g,F,R,fill,ends,arms⟩:=Far.bounded_arms M hn hB S A C six two
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  have count:=collar_size R hb
  have size:=R.size
  have total:=(diagram_faces (Classification.MinimumStress.original M).val).2
  have n : (((Classification.MinimumStress.original M).val).m)=30:=M.trace_initial.symm ▸ hn
  have all : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42:=by have h:Fintype.card (((Classification.MinimumStress.original M).val).Face)=(((Classification.MinimumStress.original M).val).faces.card):=Fintype.card_coe _;omega
  refine ⟨B,f,g,F,R,fill,ends,arms,source_inj R hb,count,?_⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,all,count]
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.ShortSeparator
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns B15.PositiveCells.ShellFan DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)
local notation "s" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z
local instance : NeZero P.size:=⟨by have:=P.size_ge_three;omega⟩

def receiver (rev : Bool) (k : ℕ) : Fin P.size := if rev then Z.root-(k:Fin P.size) else Z.root+(k:Fin P.size)

theorem nextReceiver (rev : Bool) (k : ℕ) :
    if rev then finRotate P.size (receiver M P full Z rev (k+1))=receiver M P full Z rev k
    else receiver M P full Z rev (k+1)=finRotate P.size (receiver M P full Z rev k) := by
  cases rev <;> simp only [receiver,ite_false,ite_true,Bool.false_eq_true,finRotate_apply,Nat.cast_add,Nat.cast_one] <;> ring

private theorem forwardShell (k : ℕ) : shell M P full Z k=Z.root+(k:Fin P.size) := by
  apply Fin.ext
  simp only [shell,finRotate_iterate_val,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]

theorem width_at (rev : Bool) (i : Fin (P.size-1)) :
    (readWord rev (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P full Z))[i.val]?=
      some (width M P full (receiver M P full Z rev (i.val+1))) := by
  let raw:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P full Z
  have len : raw.length=P.size-1:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.totals M P full Z).1
  have pos (j : Fin (P.size-1)) : raw[j.val]?=some (width M P full (shell M P full Z (j.val+1))) := by
    have lt : j.val<raw.length:=len.symm ▸ j.isLt
    rw [List.getElem?_eq_getElem lt]
    simp only [raw,DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord,List.getElem_ofFn]; rfl
  cases rev
  · simpa only [readWord,Bool.false_eq_true,ite_false,receiver,forwardShell] using pos i
  · have room : i.val<raw.length := len.symm ▸ i.isLt
    have right:=pos i.rev
    have sub : i.rev.val=raw.length-1-i.val := by change P.size-1-(i.val+1)=_;rw [len];omega
    have total : (i.rev.val+1)+(i.val+1)=P.size := by
      have lt:=i.isLt
      change (P.size-1-(i.val+1)+1)+(i.val+1)=_;omega
    have cancel : ((i.rev.val+1:ℕ):Fin P.size)+((i.val+1:ℕ):Fin P.size)=0 := by
      rw [←Nat.cast_add,total,Fin.natCast_self]
    have addr : shell M P full Z (i.rev.val+1)=receiver M P full Z true (i.val+1) := by
      rw [forwardShell]
      change Z.root+_=Z.root-_
      exact eq_sub_iff_add_eq.mpr (by rw [add_assoc,cancel,add_zero])
    change raw.reverse[i.val]?=_
    rw [List.getElem?_reverse room,←sub,right,addr]

theorem terminus (i : Fin P.size) : first M P (finRotate P.size i)=index M P i := by
  change index M P ((finRotate P.size).symm (finRotate P.size i))=_
  rw [Equiv.symm_apply_apply]

theorem span (hb : M.diagram.B=16) (few : ears D≤1) (i : Fin P.size) :
    Fin.cast hb (index M P i)=Fin.cast hb (first M P i)+(steps M P full i:Fin 16) := by
  have e:=serial_at M P full few i _ (le_refl (width M P full i))
  change serial M P full i ⟨width M P full i,_⟩=path D (first M P i) (steps M P full i) at e
  rw [last_serial] at e
  rw [e,LongCells.SixRing.Bank.owner_phase hb]

def signedOwner (hb : M.diagram.B=16) (rev : Bool) (i : Fin P.size) : Fin 16 :=
  if rev then 2+Fin.cast hb s-Fin.cast hb (index M P i)
  else Fin.cast hb (first M P i)-Fin.cast hb s

theorem advanceOwner (hb : M.diagram.B=16) (few : ears D≤1) (rev : Bool) (k : ℕ) :
    signedOwner M P full Z hb rev (receiver M P full Z rev (k+1))=
    signedOwner M P full Z hb rev (receiver M P full Z rev k)+(steps M P full (receiver M P full Z rev k):Fin 16) := by
  have step:=nextReceiver M P full Z rev k
  cases rev
  · change receiver M P full Z false (k+1)=finRotate P.size (receiver M P full Z false k) at step
    simp only [signedOwner,Bool.false_eq_true,ite_false,step,terminus,span M P full hb few];ring
  · change finRotate P.size (receiver M P full Z true (k+1))=receiver M P full Z true k at step
    have same : first M P (receiver M P full Z true k)=index M P (receiver M P full Z true (k+1)) :=
      (congrArg (first M P) step).symm.trans (terminus M P _)
    have en:=span M P full hb few (receiver M P full Z true k)
    simp only [signedOwner,ite_true]
    rw [en,same];ring

theorem offRoot (rev : Bool) (i : Fin (P.size-1)) : receiver M P full Z rev (i.val+1)≠Z.root := by
  let j : Fin P.size:=((i.val+1:ℕ):Fin P.size)
  have ne : j≠0 := by
    intro h
    have v:=congrArg Fin.val h
    have lt:=i.isLt
    dsimp only [j] at v
    simp only [Fin.val_natCast,Fin.val_zero] at v
    rw [Nat.mod_eq_of_lt (by omega)] at v
    omega
  cases rev
  · change Z.root+j≠Z.root
    intro h;exact ne (add_left_cancel (h.trans (add_zero _).symm))
  · change Z.root-j≠Z.root
    intro h
    have t:=congrArg (fun a : Fin P.size=>a+j) h
    exact ne (add_left_cancel (show Z.root+j=Z.root+0 from by simpa only [sub_add_cancel,add_zero] using t.symm))

theorem rootOwner (hb : M.diagram.B=16) (few : ears D≤1) (rev : Bool)
    (side : (if rev then width M P full Z.root-1-Z.seam.val else Z.seam.val)=0) :
    signedOwner M P full Z hb rev Z.root=0 := by
  have ear:=(positions M P full Z hb few).anchor
  have room:=Z.seam.isLt
  have path:=LongCells.SixRing.Bank.owner_phase hb (first M P Z.root) Z.seam.val
  rw [←ear] at path
  cases rev
  · change Z.seam.val=0 at side
    simp only [signedOwner,Bool.false_eq_true,ite_false,path,side,Nat.cast_zero,add_zero,sub_self]
  · change width M P full Z.root-1-Z.seam.val=0 at side
    have cut : width M P full Z.root=Z.seam.val+1 := by omega
    have mass:=Z.widths Z.root
    rw [ite_eq_left rfl,cut] at mass
    rw [signedOwner,ite_eq_left rfl,path,span M P full hb few,mass]
    push_cast;ring

/-- For each selected strip column, its normalized owner phase is exactly
2 plus the root's extra ordinary SOO count plus the preceding source
digits. This identity holds for the actual ear's jointly chosen reading. -/
theorem sourceOwner (hb : M.diagram.B=16) (few : ears D≤1) (rev : Bool)
    (side : (if rev then width M P full Z.root-1-Z.seam.val else Z.seam.val)=0)
    (j : ℕ) (lim : j≤P.size-1) :
    let w:=readWord rev (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P full Z)
    signedOwner M P full Z hb rev (receiver M P full Z rev (j+1))=
      ((2+(width M P full Z.root-1)+(w.take j).sum:ℕ):Fin 16) := by
  let w:=readWord rev (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P full Z)
  change signedOwner M P full Z hb rev (receiver M P full Z rev (j+1))=((2+_+(w.take j).sum:ℕ):Fin 16)
  have length : w.length=P.size-1 := by
    have e:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.totals M P full Z).1
    cases rev <;> simpa only [w,readWord,Bool.false_eq_true,ite_false,ite_true,List.length_reverse] using e
  induction j with
  | zero =>
    have init : receiver M P full Z rev 0=Z.root := by cases rev <;> simp [receiver]
    have mass:=Z.widths Z.root
    rw [ite_eq_left rfl] at mass
    rw [advanceOwner M P full Z hb few,init,rootOwner M P full Z hb few rev side,zero_add,mass]
    simp only [List.take_zero,List.sum_nil,add_zero]
    have room:=Z.seam.isLt
    exact congrArg (fun n : ℕ=>(n:Fin 16)) (by omega)
  | succ j ih =>
    have lt : j<P.size-1:=by omega
    let i : Fin (P.size-1):=⟨j,lt⟩
    let curr:=receiver M P full Z rev (j+1)
    have digit:=width_at M P full Z rev i
    have read : j<w.length := length.symm ▸ lt
    change w[j]?=some (width M P full curr) at digit
    rw [List.getElem?_eq_getElem read] at digit
    have widthEq:=Z.widths curr
    rw [ite_eq_right (offRoot M P full Z rev i),add_zero] at widthEq
    rw [advanceOwner M P full Z hb few,ih lt.le,List.take_succ_eq_append_getElem read,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,Option.some.inj digit]
    change ((2+_+_:ℕ):Fin 16)+(steps M P full curr:Fin 16)=_
    rw [widthEq]
    push_cast;ring

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
end
