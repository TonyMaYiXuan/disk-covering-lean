module

public import DiskCovering.N29.Lower.B15.Four.ShellPaths

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

abbrev central (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) := onBlock D.labels.1 Q
abbrev shellSet (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) := shell Q (positiveOwners d) D.labels.1
abbrev deepSet (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) := Q\shellSet D Q
abbrev starts (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin 10→Fin n) := earStarts (central D Q) v

structure Network (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin 10→Fin n) where
  k : Fin 4
  w : Fin 4 ↪ Fin n
  pos : Corner k→Fin 10
  back : Fin 10→Fin 4
  shell_labels : Finset.univ.image v=shellSet D Q
  vi : Function.Injective v
  sites : Finset.univ.image w=deepSet D Q
  DD : (sourceSides.get k).image (fun e=>e.image w)=innerEdges (onBlock (diskEdges D.labels.1) Q) (deepSet D Q)
  DDD : (sourceTriangles.get k).image (fun f=>f.image w)=(central D Q).filter (fun f=>f⊆deepSet D Q)
  junctions : Rungs (central D Q) k w v pos
  faces : drawnComplex (starts D Q v) k w v back pos=central D Q
  disjointTips : ∀ i∈starts D Q v,B18.K9.Classification.Eighteen.Chord.slot i 1∉starts D Q v
  incidence : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v

namespace Network
variable (N : Network D Q v)
def U (j : Fin 10):=adjacentDeep D (v j) N.w
def fanSides (j : Fin 10):=localSides N.k (N.U j)
def dss (j : Fin 10) (z : Fin 4):=(live (starts D Q v)).filter (fun i=>j∈corePair (starts D Q v) i ∧ N.back i=z)
def sdd (j : Fin 10) (z : Fin 4):=(N.fanSides j).filter (fun e=>z∈e)
def mixed (j : Fin 10) (z : Fin 4):=(central D Q).filter (fun f=>v j∈f ∧ N.w z∈f)

include N

theorem shell_mem (j : Fin 10) : v j∈shellSet D Q:=N.shell_labels ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
theorem deep_mem (z : Fin 4) : N.w z∈deepSet D Q:=N.sites ▸ Finset.mem_image_of_mem N.w (Finset.mem_univ z)
theorem apart (j : Fin 10) (z : Fin 4) : v j≠N.w z:=fun h=>(Finset.mem_sdiff.mp (N.deep_mem z)).2 (h ▸ N.shell_mem j)
theorem s_in (j : Fin 10) : v j∈Q:=(Finset.mem_filter.mp (N.shell_mem j)).1
theorem d_in (z : Fin 4) : N.w z∈Q:=(Finset.mem_sdiff.mp (N.deep_mem z)).1

theorem getSDD {j : Fin 10} {e} (m : e∈sourceSides.get N.k) :
    insert (v j) (e.image N.w)∈central D Q ↔ e∈N.fanSides j := by
  have h:=junction_induced (N.s_in j) (fun bad=>(Finset.mem_sdiff.mp bad).2 (N.shell_mem j)) N.sites N.DD e m
  change _ ↔ e∈(sourceSides.get N.k).filter (fun e=>e⊆N.U j)
  rw [show e∈(sourceSides.get N.k).filter (fun t => t⊆N.U j) ↔ e⊆N.U j from
    ⟨fun mem => (Finset.mem_filter.mp mem).2,fun mem => Finset.mem_filter.mpr ⟨m,mem⟩⟩]
  exact h

theorem images (j : Fin 10) (z : Fin 4) :
    N.mixed j z=(N.dss j z).image (keptFace (starts D Q v) v N.w N.back) ∪
      (N.sdd j z).image (fun e=>insert (v j) (e.image N.w)) := by
  let B:=starts D Q v
  let K:=keptFace B v N.w N.back
  let R (e : Finset (Fin 4)):=insert (v j) (e.image N.w)
  have old (i : Fin 10) : v j∈K i ↔ j∈corePair B i := by
    simp [K,keptFace,coreFace,corePair,N.vi.eq_iff,N.apart]
  have inner (i : Fin 10) : N.w z∈K i ↔ N.back i=z := by
    simp [K,keptFace,coreFace,(N.apart i z).symm,(N.apart (coreNext B i) z).symm,N.w.injective.eq_iff,eq_comm]
  have innerJ (e : Finset (Fin 4)) : N.w z∈R e ↔ z∈e:=by
    simp [R,(N.apart j z).symm,Finset.mem_image,N.w.injective.eq_iff]
  have outerJ (i : Corner N.k) : v j∈junctionFace N.k N.w v N.pos i ↔ j=N.pos i:=by
    constructor
    · intro h;rcases Finset.mem_insert.mp h with a|a
      · exact N.vi a
      · obtain ⟨u,_,eq⟩:=Finset.mem_image.mp a;exact (N.apart j u eq.symm).elim
    · rintro rfl;exact Finset.mem_insert_self _ _
  have yes {i} (m : i∈live B): K i∈central D Q:=N.faces ▸
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem K m)))
  ext f
  constructor
  · intro h
    obtain ⟨fm,vs,wz⟩:=Finset.mem_filter.mp h
    have scenarios:=N.faces.symm ▸ fm
    rcases Finset.mem_union.mp scenarios with some|deep
    · rcases Finset.mem_union.mp some with shell|junction
      · rcases Finset.mem_union.mp shell with ear|surv
        · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ear
          simp only [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace,Finset.mem_insert,Finset.mem_singleton] at wz
          rcases wz with h|h|h <;> exact (N.apart _ z h.symm).elim
        · obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp surv
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem K (Finset.mem_filter.mpr
            ⟨im,(old i).mp vs,(inner i).mp wz⟩))
      · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp junction
        have eq:=(outerJ i).mp vs
        have same : junctionFace N.k N.w v N.pos i=R (walkEdge N.k i):=by simp only [junctionFace,R,eq]
        rw [same] at fm wz
        have em:=(N.getSDD (j:=j) (walk_sides N.k i)).mp fm
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨walkEdge N.k i,Finset.mem_filter.mpr
          ⟨em,(innerJ _).mp wz⟩,same.symm⟩)
    · have sub:=(Finset.mem_filter.mp (N.DDD ▸ deep)).2
      exact ((Finset.mem_sdiff.mp (sub vs)).2 (N.shell_mem j)).elim
  · intro h
    rcases Finset.mem_union.mp h with left|right
    · obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp left
      obtain ⟨active,slot,support⟩:=Finset.mem_filter.mp im
      exact Finset.mem_filter.mpr ⟨yes active,(old i).mpr slot,(inner i).mpr support⟩
    · obtain ⟨e,em,rfl⟩:=Finset.mem_image.mp right
      obtain ⟨side,hit⟩:=Finset.mem_filter.mp em
      exact Finset.mem_filter.mpr ⟨(N.getSDD (Finset.mem_filter.mp side).1).mpr side,
        Finset.mem_insert_self _ _,(innerJ _).mpr hit⟩

end Network
end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
