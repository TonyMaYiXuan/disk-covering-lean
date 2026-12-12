module

public import DiskCovering.N29.Lower.B15.Four.ShellDegrees

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Network
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n} (N : Network D Q v)

theorem incidence_count (j : Fin 10) (z : Fin 4) (zm : z∈N.U j) :
    (N.dss j z).card+(N.sdd j z).card=2 := by
  let B:=starts D Q v
  let K:=keptFace B v N.w N.back
  let R (e : Finset (Fin 4)):=insert (v j) (e.image N.w)
  have memR {e} (i : Fin 10) : v i∈R e ↔ i=j := by
    constructor
    · intro t;rcases Finset.mem_insert.mp t with h|h
      · exact N.vi h
      · obtain ⟨w,_,h⟩:=Finset.mem_image.mp h;exact (N.apart i w h.symm).elim
    · rintro rfl;exact Finset.mem_insert_self _ _
  have card1 : Set.InjOn K (N.dss j z : Set (Fin 10)):=by
    intro a am b bm eq
    have shell (i : Fin 10) : K i∩shellSet D Q=(corePair B i).image v:=by
      ext t
      simp only [K,keptFace,coreFace,corePair,Finset.mem_inter,Finset.image_insert,Finset.image_singleton,
        Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl|rfl|rfl),inS⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact ((Finset.mem_sdiff.mp (N.deep_mem _)).2 inS).elim
      · rintro (rfl|rfl)
        · exact ⟨Or.inl rfl,N.shell_mem _⟩
        · exact ⟨Or.inr (Or.inl rfl),N.shell_mem _⟩
    have sides:=Finset.image_injective N.vi ((shell a).symm.trans ((congrArg (fun f=>f∩shellSet D Q) eq).trans (shell b)))
    exact (finite_pairs B N.disjointTips).2.2.2.2.1 _ (Finset.mem_filter.mp am).1 _ (Finset.mem_filter.mp bm).1 sides
  have card2 : Function.Injective R:=by
    intro e f eq
    have off (b : Finset (Fin 4)) : v j∉b.image N.w:=by intro h;obtain ⟨u,_,t⟩:=Finset.mem_image.mp h;exact N.apart j u t.symm
    have erased:=congrArg (fun t : Finset (Fin n)=>t.erase (v j)) eq
    change (insert (v j) (e.image N.w)).erase (v j)=(insert (v j) (f.image N.w)).erase (v j) at erased
    rw [Finset.erase_insert (off e),Finset.erase_insert (off f)] at erased
    exact Finset.image_injective N.w.injective erased
  have no : Disjoint ((N.dss j z).image K) ((N.sdd j z).image R):=by
    apply Finset.disjoint_left.mpr
    intro f a b
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp a
    obtain ⟨e,_,eq⟩:=Finset.mem_image.mp b
    have one : v i∈R e:=eq.symm ▸ (show v i∈K i by simp [K,keptFace,coreFace])
    have two : v (coreNext B i)∈R e:=eq.symm ▸ (show v (coreNext B i)∈K i by simp [K,keptFace,coreFace])
    exact ((finite_pairs B N.disjointTips).2.1 i (Finset.mem_filter.mp im).1).2
      (((memR _).mp two).trans ((memR _).mp one).symm)
  let edge : Finset (Fin n):={v j,N.w z}
  have trueEdge : edge∈onBlock (diskEdges D.labels.1) Q:=Finset.mem_filter.mpr
    ⟨mem_neighbors.mp (Finset.mem_filter.mp zm).2,
      Finset.insert_subset_iff.mpr ⟨N.s_in j,Finset.singleton_subset_iff.mpr (N.d_in z)⟩⟩
  have internal : edge∉cyclicEdges v:=by
    intro m;obtain ⟨a,_,eq⟩:=Finset.mem_image.mp m
    have hit : N.w z∈edge := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [←eq] at hit
    exact (Finset.mem_insert.mp hit).elim (fun h=>N.apart _ _ h.symm)
      (fun h=>N.apart _ _ (Finset.mem_singleton.mp h).symm)
  have cost:=N.incidence edge trueEdge
  rw [ite_eq_right internal] at cost
  have q : (N.mixed j z).card=2:=by simpa only [mixed,edge,Finset.insert_subset_iff,Finset.singleton_subset_iff] using cost
  rw [N.images j z,Finset.card_union_of_disjoint no,Finset.card_image_of_injOn card1,Finset.card_image_of_injective _ card2] at q
  exact q

theorem bills (j : Fin 10) (z : Fin 4) :
    let B:=starts D Q v
    (N.dss j z).card=if j∈live B then debit z (N.back (prev B j))+debit z (N.back j) else 0 := by
  let B:=starts D Q v
  have localR:=local_rim B N.disjointTips j
  have eq : N.dss j z=((live B).filter (fun i=>j∈corePair B i)).filter (fun i=>N.back i=z):=by
    unfold dss
    ext i
    simp only [Finset.mem_filter,and_assoc]
    rfl
  change _ = if j∈live B then debit z (N.back (prev B j))+debit z (N.back j) else 0
  rw [eq]
  by_cases liveJ : j∈live B
  · rw [ite_eq_left liveJ,(localR.1 liveJ).2.2.2]
    have ne:=(localR.1 liveJ).2.1
    rw [Finset.filter_insert,Finset.filter_singleton]
    by_cases a : N.back (prev B j)=z <;> by_cases b : N.back j=z
    · simp [a,b,ne,debit]
    · simp [a,b,Ne.symm b,debit]
    · simp [a,Ne.symm a,b,debit]
    · simp [a,Ne.symm a,b,Ne.symm b,debit]
  · rw [ite_eq_right liveJ,localR.2 liveJ];simp

theorem support_in {j i : Fin 10} (active : i∈live (starts D Q v)) (touch : j∈corePair (starts D Q v) i) :
    N.back i∈N.U j := by
  let B:=starts D Q v
  let K:=keptFace B v N.w N.back
  have fm : K i∈central D Q:=N.faces ▸ Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem K active)))
  have vmem : v j∈K i:=by
    change j∈corePair B i at touch
    rcases Finset.mem_insert.mp touch with h|h
    · simp [K,keptFace,coreFace,h]
    · simp [K,keptFace,coreFace,Finset.mem_singleton.mp h]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjacent_of_face (Finset.mem_filter.mp fm).1 (N.apart _ _) vmem
    (by simp [K,keptFace,coreFace])⟩

/-- A live shell point follows one actual deep path from its preceding DSS support
to its following DSS support. A removed ear tip has no incident original SDD. -/
theorem shell_path (A : Autonomous d mark r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (big : 4<(central D Q).card) (j : Fin 10) :
    let B:=starts D Q v
    (j∈live B → ∃ p : Path,LocalPath (N.fanSides j) (N.U j) (N.back (prev B j)) (N.back j) p) ∧
    (j∉live B → N.U j=∅) := by
  let B:=starts D Q v
  have free:=no_local_triangle A attach big (fun _ h=>(Finset.mem_sdiff.mp h).1) (N.s_in j)
    (fun h=>(Finset.mem_sdiff.mp h).2 (N.shell_mem j)) N.sites N.DDD
  have total (z) (h : z∈N.U j):=N.incidence_count j z h
  constructor
  · intro jm
    have left:=(local_rim B N.disjointTips j).1 jm
    obtain ⟨deg,list,shape⟩:=path_cases N.k (N.U j) (N.back (prev B j)) (N.back j) free
      (N.support_in left.1 (by
        change j∈({prev B j,coreNext B (prev B j)}:Finset (Fin 10))
        rw [left.2.2.1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) (N.support_in jm (by simp [corePair])) (by
        intro z zm
        have h:=total z zm;have b:=N.bills j z
        dsimp only at b
        rw [ite_eq_left jm] at b
        change (N.dss j z).card+incDegree (localSides N.k (N.U j)) z=2 at h
        rw [b] at h
        change incDegree (localSides N.k (N.U j)) z+debit z (N.back (prev B j))+debit z (N.back j)=2
        change debit z (N.back (prev B j))+debit z (N.back j)+incDegree (localSides N.k (N.U j)) z=2 at h
        calc
          _ = debit z (N.back (prev B j))+debit z (N.back j)+incDegree (localSides N.k (N.U j)) z := by ac_rfl
          _ = 2 := h)
    exact ⟨⟨deg,list⟩,shape⟩
  · intro off
    apply empty_path _ _ free
    intro z zm
    have b:=N.bills j z
    dsimp only at b
    rw [ite_eq_right off] at b
    have sum:=total z zm;rw [b,zero_add] at sum
    exact sum

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Network
