module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Ring
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar
open Root (upperRadius)
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B16.LowDegree.WeakNine

structure Entry where
  word : List Nat
  mark : Nat
  offset : Nat
  deriving DecidableEq

namespace Entry
def run (s : Entry) (i : Nat) := (s.word.take i).sum
def advance (s : Entry) (i : Nat) := s.word.getD i 0-(if i=s.mark then 1 else 0)
def position (s : Entry) (i j : Nat) := j+if i=s.mark ∧ s.offset<j then 1 else 0
def owner (n : Nat) := siteAt (16+n%16)
def shell (i : Nat) := siteAt (32+i)
def endOwner (s : Entry) (i : Nat) := owner ((s.word.take (i+1)).sum)
def first (s : Entry) := s.run s.mark+s.offset
def tip (s : Entry) := (s.first+1)%16
def key (s : Entry) := DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("ring:"++String.join (s.word.map toString)++"e"++toString s.tip)

def soo (s : Entry) (i j : Nat) : WideCore.Payment.Triple :=
  ⟨owner (s.run i+s.position i j),owner (s.run i+s.position i (j+1)),shell i⟩
def sso (s : Entry) (i : Nat) : WideCore.Payment.Triple :=
  ⟨shell i,s.endOwner i,shell ((i+1)%s.word.length)⟩
def ear (s : Entry) : WideCore.Payment.Triple:=⟨owner s.first,owner (s.first+1),owner (s.first+2)⟩
def listing (s : Entry) := (List.range s.word.length).flatMap fun i=>(List.range (s.advance i)).map (s.soo i)
def border (s : Entry) := (List.range s.word.length).map s.sso
def kept (s : Entry) := DiskCovering.N28.Lower.B16.LowDegree.PortBalance.polygon (((List.range 16).filter (fun j=>j != s.tip)).map owner)
def trace (f : WideCore.Payment.Triple) : List Arc:=WideCore.Payment.trace f
def neg (f : WideCore.Payment.Triple) : List Arc:=DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.minus f.a f.b f.c
def band (s : Entry) := s.kept++s.listing.flatMap neg
def forms (s : Entry) := (s.listing++[s.ear]).map (fun f=>Shape.face f.a f.b f.c)
def geometry (s : Entry) :=
  DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees (s.kept++trace s.ear) (cycle 16 16) &&
    DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees s.band (cycle 32 s.word.length++s.border.flatMap trace)
def basic (s : Entry) (q : Charge) := DiskCovering.N28.Lower.B16.LowDegree.TangentRing.accepts s.word q ||
  (shape q).any (fun h=>(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.list ⟨s.word,#[]⟩).any (fun g=>shape g==some h))
def extra (s : Entry) (q : Charge) := (shape q).any (fun h=>s.forms.contains h ||
  h==Shape.area s.kept (37*triangleCap-27/100) || h==Shape.area s.band (22*triangleCap))
def accepts (s : Entry) (r : Row) := r.key==s.key && s.geometry &&
  r.charges.all (fun q=>s.basic q || s.extra q)

end Entry

noncomputable section
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
open scoped Classical BigOperators
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E)
variable {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 16 C.count rev) (H : DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.Faces T S O)

def chosen : Entry:=⟨raw T S,(S.map.symm T.cut.1).val,cutOffset T rev⟩
abbrev points (h16 : C.count=16) (hk : k≤11) (tail : Site→Point) := (layout T S O H h16 hk tail).point
def actual (f : WideCore.Payment.Triple) (z : Site→Point) := (Shape.face f.a f.b f.c).Holds z

theorem size (j : Fin k) : (chosen T S).advance j.val=A.advance (S.map j) := by
  have id : j.val=(S.map.symm T.cut.1).val ↔ S.map j=T.cut.1 := by
    rw [←Fin.ext_iff,S.map.eq_symm_apply]
  have hj : j.val < (raw T S).length := by simpa only [raw,List.length_ofFn] using j.isLt
  change (raw T S).getD j.val 0 - (if j.val=(S.map.symm T.cut.1).val then 1 else 0) = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  have entry : (raw T S)[j.val] = T.advances (S.map j) := List.getElem_ofFn hj
  rw [entry, DiskCovering.N28.Lower.Classification.OuterEar.Reading.advances]
  by_cases equal : S.map j = T.cut.1
  · rw [ite_eq_left (id.mpr equal), ite_eq_left equal]
    omega
  · rw [ite_eq_right (mt id.mp equal), ite_eq_right equal]
    omega

theorem offset (j : Fin k) (v : Fin (A.advance (S.map j)+1)) :
    (chosen T S).position j.val v.val=localOffset T S j v := by
  have id : j.val=(S.map.symm T.cut.1).val ↔ S.map j=T.cut.1 := by rw [←Fin.ext_iff,S.map.eq_symm_apply]
  simp only [offset_eq,Entry.position,chosen,id]

variable (h16 : C.count=16) (hk : k≤11) (tail : Site→Point)

theorem own_point (j : Nat) : points T S O H h16 hk tail (Entry.owner j)=reflected rev (d (C.owner (O.map (Fin.ofNat 16 j)))) :=
  (layout T S O H h16 hk tail).owner (Fin.ofNat 16 j)

theorem shell_point (j : Fin k) :
    points T S O H h16 hk tail (Entry.shell j.val)=reflected rev (d (A.rim.vertex (S.map j))) := by
  let M:=layout T S O H h16 hk tail
  have len : (raw T S).length=k:=by simp [raw]
  let i:=Fin.cast len.symm j
  have eq:=M.shellSite i
  change M.point (Entry.shell j.val)=reflected rev (d (A.rim.vertex (((UnmarkedRing.Reading.castSource len S)).map i))) at eq
  have inv : Fin.cast len i = j := Fin.ext rfl
  rw [cast_map, inv] at eq
  exact eq

theorem middle_face (hn : NormalizedCover d upperRadius) (i : Fin k) (j : Fin (A.advance (S.map i))) :
    actual ((chosen T S).soo i.val j.val) (points T S O H h16 hk tail) := by
  obtain ⟨f,face⟩:=H.middle i j
  have eq : f.val={C.owner (O.map (Fin.ofNat 16 (run T S i+localOffset T S i j.castSucc))),
      C.owner (O.map (Fin.ofNat 16 (run T S i+localOffset T S i j.succ))),A.rim.vertex (S.map i)} := by
    rw [face]; ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have q:=witness hn f eq rev
  change ∃ p,sqDist p _=sqDist p _ ∧ sqDist p _=sqDist p _ ∧ sqDist p _≤upperRadius^2
  dsimp only [Entry.soo,Entry.run]
  simp only [own_point,shell_point]
  simpa only [←offset T S i j.castSucc,←offset T S i j.succ,Fin.val_castSucc,Fin.val_succ,run,show (chosen T S).word = raw T S from rfl] using q

theorem shell_face (hn : NormalizedCover d upperRadius) (i : Fin k) :
    actual ((chosen T S).sso i.val) (points T S O H h16 hk tail) := by
  obtain ⟨f,face⟩:=H.rim i
  have id : ((raw T S).take (i.val+1)).sum=run T S i+T.advances (S.map i):=by
    rw [List.take_succ_eq_append_getElem (by simpa only [raw,List.length_ofFn] using i.isLt),List.sum_append,List.sum_singleton]
    simp [run,raw,List.getElem_ofFn]
  have eq : f.val={A.rim.vertex (S.map i),C.owner (O.map (Fin.ofNat 16 ((raw T S).take (i.val+1)).sum)),
      A.rim.vertex (S.map (finRotate k i))} := by rw [id,face];ext x;simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have hlen : (chosen T S).word.length=k:=by simp [chosen,raw]
  unfold actual WeakNine.Shape.Holds Entry.sso Entry.endOwner
  simp only [hlen,←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,own_point,shell_point]
  exact witness hn f eq rev

include H in
theorem ear_set : E.val.val={C.owner (O.map (Fin.ofNat 16 (chosen T S).first)),
    C.owner (O.map (Fin.ofNat 16 ((chosen T S).first+1))),C.owner (O.map (Fin.ofNat 16 ((chosen T S).first+2)))} := by
  obtain ⟨i,eq,h⟩:=ear_vertices T S H
  have id : i=S.map.symm T.cut.1:=(S.map.eq_symm_apply.mpr eq)
  subst i; exact h

theorem all_faces (hn : NormalizedCover d upperRadius) {f : WideCore.Payment.Triple}
    (hf : f∈(chosen T S).listing++[(chosen T S).ear]) : actual f (points T S O H h16 hk tail) := by
  rcases List.mem_append.mp hf with finite|last
  · obtain ⟨i,hi,here⟩:=List.mem_flatMap.mp finite
    have ik : i<k:=by simpa [chosen,raw] using (List.mem_range.mp hi)
    let u:Fin k:=⟨i,ik⟩
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp here
    exact middle_face T S O H h16 hk tail hn u ⟨j,(size T S u) ▸ List.mem_range.mp hj⟩
  · rw [List.mem_singleton] at last
    subst f
    unfold actual WeakNine.Shape.Holds Entry.ear
    simp only [own_point]
    exact witness hn E.val (ear_set T S O H) rev

end
end DiskCovering.N28.Lower.B16.LowDegree.SingleEar
