module

public import DiskCovering.N28.Lower.B17.MarkedBaseChecks

@[expose] public section

namespace DiskCovering.N28.Lower.B17.MarkedBase
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Classification.OuterEar.ClippedAnnulus
open ClippedNinePorts.MarkedWords DiskCovering.N28.Lower.Energy.Area.BandWords Classification.AnnularReading
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d}

structure Chart (A : Frame d σ C) (hQ : originalBlock A.root=interiorSites d) (E : OwnerFace d) (w : Word) where
  reading : Classification.OuterEar.Reading A hQ E
  reverse : Bool
  shellMap : Reading 9 A.rim.size reverse
  ownerMap : Reading 17 C.count reverse
  incidence : Faces reading shellMap ownerMap
  length : w.length=9
  width : ∀ i : Fin 9,original (digit w i)=reading.advances (shellMap.map i)
  kept : ∀ i : Fin 9,DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance (digit w i)=A.advance (shellMap.map i)
  mark : ∀ i : Fin 9,4≤digit w i ↔ shellMap.map i=reading.cut.1
  shift : ∀ i : Fin 9,shellMap.map i=reading.cut.1 → offset (digit w i)=cutOffset reading reverse

def shell_order (h9 : A.rim.size=9) (b : Bool) (t : Fin 9) : Reading 9 A.rim.size b := by
  let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order b t
  let e:=finCongr h9.symm
  refine ⟨R.trans e,?_⟩
  have trans (i : Fin 9) : e (finRotate 9 i)=finRotate A.rim.size (e i) := by
    apply Fin.ext
    change (finRotate 9 i).val = (finRotate A.rim.size (e i)).val
    simp only [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (i.val+1)%9 = (i.val+1)%A.rim.size
    rw [h9]
  intro i
  cases b
  · change e (finRotate 9 i+t)=finRotate _ (e (i+t))
    rw [←trans]; apply congrArg e; simp only [finRotate_apply]; abel
  · change finRotate _ (e (finRotate 9 i+t).rev)=e (i+t).rev
    rw [←trans]; apply congrArg e; simp only [finRotate_apply,Fin.rev_add]; abel

private theorem ordinary_code {k : Nat} (hk : k≤3) (b : Bool) :
    let v:=if b then reflectTag k else k
    original v=k ∧ DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance v=k ∧ ¬4≤v := by
  interval_cases k <;> cases b <;> decide

private theorem marked_code {k j : Nat} (hk : 0<k ∧ k≤2) (hj : j<k) (b : Bool) :
    let raw:=if k=1 then 4 else if j=0 then 5 else 6
    let v:=if b then reflectTag raw else raw
    original v=k+1 ∧ DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance v=k ∧ 4≤v ∧ offset v=if b then k-(j+1) else j := by
  obtain ⟨h1,h2⟩:=hk
  interval_cases k <;> interval_cases j <;> cases b <;> decide

theorem original_chart_ordered (h17 : C.count=17) (h9 : A.rim.size=9) (T : Classification.OuterEar.Reading A hQ E)
    (small : ∀i,T.advances i≤3) (m : Move) (ht : m.turn<9) :
    ∃ L : Chart A hQ E (action m (mark (DiskCovering.N28.Lower.B17.OriginalMarked.raw T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.tag T))),
      L.reverse=m.flip ∧ ∀i,L.shellMap.map i=Fin.cast h9.symm (DiskCovering.N28.Lower.B17.OrientedPorts.order m.flip ⟨m.turn,ht⟩ i) := by
  let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order m.flip ⟨m.turn,ht⟩
  let S:=shell_order (A:=A) h9 m.flip ⟨m.turn,ht⟩
  let a:=DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9
  let v:=DiskCovering.N28.Lower.B17.OriginalMarked.raw T h9
  let g:=mark v a (DiskCovering.N28.Lower.B17.OriginalMarked.tag T)
  let w:=action m g
  have len:g.length=9 := by simp [g,v,mark,DiskCovering.N28.Lower.B17.OriginalMarked.raw]
  have outlen:= (DiskCovering.N28.Lower.B17.OrientedPorts.reading_at len m ht).1
  obtain ⟨O,ho⟩:=actual_faces T S h17 (by decide)
  have sread (i : Fin 9) : S.map i=Fin.cast h9.symm (R i) := rfl
  have read (i : Fin 9) : g.getD i.val 0=if i=a then DiskCovering.N28.Lower.B17.OriginalMarked.tag T else v.getD i.val 0 := by
    by_cases h:i=a
    · subst i
      have av : a.val < v.length := by simpa only [v,DiskCovering.N28.Lower.B17.OriginalMarked.raw,List.length_ofFn] using a.isLt
      rw [ite_eq_left rfl]
      change (v.set a.val (DiskCovering.N28.Lower.B17.OriginalMarked.tag T)).getD a.val 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self av, Option.getD_some]
    · have ne : a.val≠i.val := fun h'=>h (Fin.ext h'.symm)
      simp only [g,mark,List.getD_eq_getElem?_getD,ite_eq_right h,List.getElem?_set_ne ne]
  have hpos : 0<A.advance T.cut.1 := by have := T.cut.2.isLt; omega
  have hupper : A.advance T.cut.1≤2 := by have h:=small T.cut.1; simp [Classification.OuterEar.Reading.advances] at h; omega
  have all (i : Fin 9) :
      original (digit w i)=T.advances (S.map i) ∧ DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance (digit w i)=A.advance (S.map i) ∧
      (4≤digit w i ↔ S.map i=T.cut.1) ∧ (S.map i=T.cut.1 → offset (digit w i)=cutOffset T m.flip) := by
    have value:=DiskCovering.N28.Lower.B17.OrientedPorts.code_at len m ht i
    change digit w i = (let x := g.getD (R i).val 0; if m.flip then reflectTag x else x) at value
    rw [read] at value
    have iff_ : R i=a ↔ S.map i=T.cut.1 := ⟨fun h=>by rw [sread,h]; simp [a,DiskCovering.N28.Lower.B17.OriginalMarked.slot],
      fun h=>Fin.ext (show (R i).val = a.val from congrArg (Fin.val : Fin A.rim.size → Nat) h)⟩
    by_cases h:S.map i=T.cut.1
    · have rr : R i=a:=iff_.2 h
      simp only [ite_eq_left rr] at value
      have chk:=marked_code ⟨hpos,hupper⟩ T.cut.2.isLt m.flip
      have vr : digit w i=if m.flip then reflectTag (DiskCovering.N28.Lower.B17.OriginalMarked.tag T) else DiskCovering.N28.Lower.B17.OriginalMarked.tag T := value
      rw [vr,h]
      simpa only [DiskCovering.N28.Lower.B17.OriginalMarked.tag,Classification.OuterEar.Reading.advances,ite_true,iff_true,true_implies,
        cutOffset,Fin.val_rev] using chk
    · have rr:R i≠a:=fun hi=>h (iff_.1 hi)
      simp only [ite_eq_right rr] at value
      have physical : v.getD (R i).val 0=A.advance (S.map i) := by
        rw [DiskCovering.N28.Lower.B17.OriginalMarked.raw_at,←sread]; simp [Classification.OuterEar.Reading.advances,h]
      rw [physical] at value
      have cap:=small (S.map i)
      simp only [Classification.OuterEar.Reading.advances,ite_eq_right h] at cap
      obtain ⟨o,k,l⟩:=ordinary_code cap m.flip
      have vr : digit w i=if m.flip then reflectTag (A.advance (S.map i)) else A.advance (S.map i) := value
      rw [vr]
      simpa [Classification.OuterEar.Reading.advances,h] using And.intro o (And.intro k l)
  exact ⟨⟨T,m.flip,S,O,ho,outlen,fun i=>(all i).1,fun i=>(all i).2.1,
    fun i=>(all i).2.2.1,fun i=>(all i).2.2.2⟩,rfl,sread⟩

theorem original_chart (h17 : C.count=17) (h9 : A.rim.size=9) (T : Classification.OuterEar.Reading A hQ E)
    (small : ∀i,T.advances i≤3) (m : Move) (ht : m.turn<9) :
    Nonempty (Chart A hQ E (action m (mark (DiskCovering.N28.Lower.B17.OriginalMarked.raw T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.tag T)))) := by
  obtain ⟨L,_⟩:=original_chart_ordered h17 h9 T small m ht
  exact ⟨L⟩

namespace Chart
variable {w : Word} (L : Chart A hQ E w)

theorem raw_map : w.map original=Classification.OuterEar.ClippedAnnulus.raw L.reading L.shellMap := by
  apply List.ext_getElem
  · simp [L.length,Classification.OuterEar.ClippedAnnulus.raw]
  intro i h₁ h₂
  have hi : i<9 := by simpa only [List.length_map,L.length] using h₁
  simpa only [digit,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (L.length.symm ▸ hi),
    Option.getD_some,Fin.val_mk,List.getElem_map,List.getElem_ofFn,Classification.OuterEar.ClippedAnnulus.raw] using L.width ⟨i,hi⟩

theorem coord (i : Fin 9) (j : Fin (A.advance (L.shellMap.map i)+1)) :
    Fin.ofNat 17 (run L.reading L.shellMap i+localOffset L.reading L.shellMap i j)=position w i j.val := by
  rw [run,←L.raw_map,offset_eq]
  simp only [position, start, L.mark]
  by_cases h:L.shellMap.map i=L.reading.cut.1
  · simp only [h,true_and,L.shift i h,Nat.add_assoc]
  · simp only [h,false_and,ite_false,Nat.add_zero]

theorem marked_tip (i : Fin 9) (h : L.shellMap.map i=L.reading.cut.1) :
    tip w=Fin.ofNat 17 (run L.reading L.shellMap i+cutOffset L.reading L.reverse+1) := by
  have eq : (∑ j : Fin 9,if 4≤digit w j then start w j+offset (digit w j)+1 else 0)=
      start w i+offset (digit w i)+1 := by
    rw [Finset.sum_eq_single i]
    · simp [(L.mark i).2 h]
    · intro b _ ne
      have nb : ¬4≤digit w b := fun m=>ne (L.shellMap.map.injective (((L.mark b).1 m).trans h.symm))
      simp [nb]
    · exact fun absent => (absent (Finset.mem_univ i)).elim
  rw [tip,eq,L.shift i h,run,←L.raw_map]
  rfl

theorem cut : E.val.val={C.owner (L.ownerMap.map (tip w-1)),C.owner (L.ownerMap.map (tip w)),
    C.owner (L.ownerMap.map (tip w+1))} := by
  obtain ⟨i,hi,h⟩:=ear_vertices L.reading L.shellMap L.incidence
  let a:=run L.reading L.shellMap i+cutOffset L.reading L.reverse
  have q : tip w=Fin.ofNat 17 (a+1):=L.marked_tip i hi
  have one : Fin.ofNat 17 (a+1)=Fin.ofNat 17 a+1 := Fin.ext (by simp [Fin.val_add,Nat.mod_add_mod])
  have next : Fin.ofNat 17 (a+2)=Fin.ofNat 17 (a+1)+1 := Fin.ext (by simp [Fin.val_add,Nat.mod_add_mod,Nat.add_assoc])
  change E.val.val={C.owner (L.ownerMap.map (Fin.ofNat 17 a)), C.owner (L.ownerMap.map (Fin.ofNat 17 (a+1))),
    C.owner (L.ownerMap.map (Fin.ofNat 17 (a+2)))} at h
  rw [q,one,add_sub_cancel_right]
  simpa only [next,one] using h

def label (v : Nat) : Fin 28 := if v<34 then C.owner (L.ownerMap.map (Fin.ofNat 17 (v-17)))
  else A.rim.vertex (L.shellMap.map (Fin.ofNat 9 (v-34)))

theorem owner_label (j : Fin 17) : L.label (owner j)=C.owner (L.ownerMap.map j) := by
  have hi:17+j.val<34 := by omega
  simp [label,owner,hi,Fin.ofNat,Nat.mod_eq_of_lt j.isLt]
theorem shell_label (j : Fin 9) : L.label (shell j)=A.rim.vertex (L.shellMap.map j) := by
  simp [label,shell,show ¬34+j.val<34 by omega,Fin.ofNat,Nat.mod_eq_of_lt j.isLt]

private theorem middle_mem {i : Fin 9} {l : Nat} (h : Face.middle i l∈faces w) : l<DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance (digit w i) := by
  simp only [faces,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_singleton,List.mem_range,
    List.mem_finRange,true_and,Face.middle.injEq] at h
  grind

/-- Every witness site in the lifted row has the three stated input centers
in an actual common Voronoi face in this one configuration. -/
theorem real_face (f : Face) (hf : f∈faces w) :
    ∃ F : VoronoiFace d,∀ v∈vertices w f,L.label v∈F.val := by
  cases f with
  | middle i l =>
    have h:=middle_mem hf
    rw [L.kept] at h
    let j:Fin (A.advance (L.shellMap.map i)):=⟨l,h⟩
    obtain ⟨F,hF⟩:=L.incidence.middle i j
    rw [L.coord i j.castSucc,L.coord i j.succ] at hF
    refine ⟨F,?_⟩
    intro v hv
    simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> simp [hF,owner_label,shell_label,j]
  | rim i =>
    obtain ⟨F,hF⟩:=L.incidence.rim i
    rw [run,←L.raw_map,←L.width] at hF
    refine ⟨F,?_⟩
    intro v hv
    simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> simp [hF,owner_label,shell_label,start]
  | ear =>
    refine ⟨E.val,?_⟩
    intro v hv
    simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> simp [L.cut,owner_label]

end Chart

end
end DiskCovering.N28.Lower.B17.MarkedBase
