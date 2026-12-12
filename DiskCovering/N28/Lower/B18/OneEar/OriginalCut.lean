module

public import DiskCovering.N28.Lower.B18.K9.Shell.Actual
public import DiskCovering.N28.Lower.B18.OneEar.Links
public import DiskCovering.N28.Lower.Classification.ClippedAnnulus

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.OriginalCut
open Root (upperRadius)
open Geometry.Basic (length)
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network Classification.AnnularReading
open DiskCovering.N28.Lower.B18.OrientedLink SingleDeep.Links
open K9.Shell.NineShell.Actual (shellOrder)
open Classification.OuterEar.ClippedAnnulus (cutOffset run)
open scoped Classical BigOperators
noncomputable section

private theorem prefix_cut {w : List Nat} (hs : w.sum=17) (j : Nat) (hj : j<w.length)
    (offset : Nat) (sm : w[j]=1 ∨ w[j]=2) (off : offset<w[j]) :
    ∃ c : Fin 17,c.val=(w.take j).sum+offset ∧ DiskCovering.N28.Lower.B18.OneEar.Links.cutOK w c=true :=by
  have en := congrArg List.sum (List.take_append_drop (j+1) w)
  rw [List.sum_append,List.take_succ_eq_append_getElem hj,List.sum_append,List.sum_singleton,hs] at en
  let c : Fin 17 := ⟨_,show (w.take j).sum+offset<17 by omega⟩
  refine ⟨c,rfl,List.any_eq_true.mpr ?_⟩
  have idx : j<((positions w).zip w).length :=by simp [positions,hj]
  have pair : ((w.take j).sum,w[j])∈(positions w).zip w :=by
    apply List.mem_of_getElem (i:=j) (h:=idx)
    simp [List.getElem_zip,positions,List.getElem_take,List.getElem_scanl,←List.sum_eq_foldl_nat]
  exact ⟨_,pair,decide_eq_true ⟨sm,by dsimp [c]; omega,by dsimp [c]; omega⟩⟩

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

variable {A} {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d}
variable (T : Classification.OuterEar.Reading A Q E) {h9 : A.rim.size=9}

def wordAt {rev : Bool} (S : Reading 9 A.rim.size rev) :=
  List.ofFn (fun i : Fin 9 => A.advance (S.map i))

private theorem before {rev : Bool} (S : Reading 9 A.rim.size rev) (i : Fin 9) (hit : S.map i=T.cut.1) :
    run T S i=((wordAt S).take i.val).sum :=by
  unfold run
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [Classification.OuterEar.ClippedAnnulus.raw,wordAt]
  intro j h _
  have small : j < i.val := by
    simpa only [List.length_take, Classification.OuterEar.ClippedAnnulus.raw, List.length_ofFn,
      Nat.min_eq_left i.isLt.le] using h
  let z : Fin 9 := ⟨j,small.trans i.isLt⟩
  have ne : S.map z≠T.cut.1 :=fun eq=> (ne_of_lt small) (congrArg Fin.val (S.map.injective (eq.trans hit.symm)))
  simp only [List.getElem_take, Classification.OuterEar.ClippedAnnulus.raw, wordAt, List.getElem_ofFn]
  change A.advance (S.map z) + (if S.map z = T.cut.1 then 1 else 0) = A.advance (S.map z)
  rw [ite_eq_right ne, Nat.add_zero]

structure Chart (h9 : A.rim.size=9) (o : Move) where
  owners : Reading 18 C.count o.flip
  faces : Classification.OuterEar.ClippedAnnulus.Faces T (shellOrder A h9 o) owners
  cut : Fin 17
  marked : Fin 9
  slot_eq : (shellOrder A h9 o).map marked=T.cut.1
  offset_eq : cut.val=((wordAt (shellOrder A h9 o)).take marked.val).sum+cutOffset T o.flip
  ear : E.val.val={C.owner (owners.map (Fin.ofNat 18 cut.val)),
    C.owner (owners.map (Fin.ofNat 18 (cut.val+1))),C.owner (owners.map (Fin.ofNat 18 (cut.val+2)))}

theorem original (h18 : C.count=18) (h9 : A.rim.size=9) (hd : (deepSites d).card=1)
    (one : Fintype.card (OwnerFace d)=1) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (small : ∀ i,T.advances i≤3) (low : (neighbors d A.root.val).card≤7) :
    ∃ (o : Move) (L : Chart T h9 o),∃ key∈keyGroups.flatten,∃ s,
      DiskCovering.N28.Lower.B18.PortShape.read true key=some s ∧ s.word=wordAt (shellOrder A h9 o) ∧
      s.cut=some L.cut.val ∧ s.full=false ∧ s.credit=0 ∧
      ∀ i∈s.marks,K9.Shell.NineShell.Links.occupied (mask A h9 o) (i+1)=false := by
  have fan (i) : A.advance i≤3 := by have h:=small i; unfold Classification.OuterEar.Reading.advances at h; omega
  obtain ⟨hlen,hz,hcyc,sum₀⟩ := DiskCovering.N28.Lower.B18.AdvanceWord.coarse A h18 h9 hu hn
  have sum₁ : (DiskCovering.N28.Lower.B18.AdvanceWord.word A h9).sum=17 := by omega
  have dig (x : Nat) (hx : x∈DiskCovering.N28.Lower.B18.AdvanceWord.word A h9) : x∈DiskCovering.N28.Lower.Energy.Area.IndexedWords.digits := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := fan (Fin.cast h9.symm i)
    simp [DiskCovering.N28.Lower.Energy.Area.IndexedWords.digits,DiskCovering.N28.Lower.B18.AdvanceWord.val]
    omega
  obtain ⟨o,hot,b,hb,bank⟩ := DiskCovering.N28.Lower.B18.OneEar.Links.bank_at_word (DiskCovering.N28.Lower.B18.AdvanceWord.word A h9) hlen sum₁ dig hz hcyc
  have ow := same_word o (show o.turn<9 from hlen ▸ hot) (DiskCovering.N28.Lower.B18.AdvanceWord.val A h9)
  let S:=shellOrder A h9 o
  let w:=wordAt S
  have read : o.word (DiskCovering.N28.Lower.B18.AdvanceWord.word A h9)=w :=ow
  have sum : w.sum=17 :=by
    have h:=A.advance_sum Q
    have eq : w.sum=∑ i,A.advance i:=(Fin.sum_ofFn _).trans (S.map.sum_comp A.advance)
    omega
  obtain ⟨O,H⟩:=Classification.OuterEar.ClippedAnnulus.actual_faces T S h18 (by decide)
  obtain ⟨i,mark,ear⟩:=Classification.OuterEar.ClippedAnnulus.ear_vertices T S H
  have hi : i.val < w.length := by simp [w,wordAt]
  have val : w[i.val] = A.advance T.cut.1 := by
    let f (j : Fin 9) := A.advance (S.map j)
    have hj : i.val < (List.ofFn f).length := by simp only [List.length_ofFn, i.isLt]
    change (List.ofFn f)[i.val]'hj = A.advance T.cut.1
    rw [List.getElem_ofFn]
    exact congrArg A.advance mark
  have n : A.advance T.cut.1 + 1 ≤ 3 := by
    simpa [Classification.OuterEar.Reading.advances] using small T.cut.1
  have off : cutOffset T o.flip<w[i.val] :=by
    rw [val]
    unfold cutOffset
    split
    · exact T.cut.2.rev.isLt
    · exact T.cut.2.isLt
  obtain ⟨c,sc,ok⟩:=prefix_cut sum _ hi _ (by rw [val] at off ⊢; omega) off
  have same : run T S i+cutOffset T o.flip=c.val :=by rw [before T S i mark]; exact sc.symm
  let L : Chart T h9 o := ⟨O,H,c,i,mark,sc,by simpa only [same] using ear⟩
  have cap := (K9.Shell.NineShell.Actual.true_count A h9 hd o).trans_le low
  obtain adm|full := SingleDeep.Links.mask_classification (mask A h9 o) (true_or_next A h9 hd hu hn o)
  · have sameWord := bank.trans read
    obtain ⟨key,hkey,s,hs,hw,cut,full,credit,holes⟩ := DiskCovering.N28.Lower.B18.OneEar.Links.shape_at_cut b hb c
      (by simpa only [sameWord] using ok) (mask A h9 o) adm cap
    exact ⟨o,L,key,hkey,s,hs,hw.trans sameWord,cut,full,credit,holes⟩
  · have h : count (mask A h9 o)=9 := by
      change (Finset.univ.filter _).card=9
      rw [Finset.filter_true_of_mem (fun i _ => full i)]
      simp
    omega

end
end DiskCovering.N28.Lower.B18.OneEar.OriginalCut
