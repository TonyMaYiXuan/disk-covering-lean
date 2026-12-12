module

public import DiskCovering.N30.Lower.B18.TwoEarsCorner
meta import DiskCovering.N30.Lower.B18.TwoEarsCorner

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev Subscribers := ↑(layer D (Q D) 1)
abbrev slots (i j : Fin D.B) := ({i,N D i}:Finset _)∪{j,N D j}

structure TwoCuts (span : MixedSpan D) where
  x : Subscribers D
  y : Subscribers D
  i : Fin D.B
  j : Fin D.B
  diff : x≠y
  first : Ear D x.val i
  second : Ear D y.val j
  original : layer D (Q D) 0={face D i,face D j}
  distinct : face D i≠face D j
  lx : (lists D span x).edges={i,N D i}
  ly : (lists D span y).edges={j,N D j}

theorem two_cuts (span : MixedSpan D) (root : InteriorVertex D.center) (two : ears D=2) : Nonempty (TwoCuts D span) :=by
  obtain ⟨a,b,ab,pair⟩:=Finset.card_eq_two.mp two
  let L:=lists D span
  have source (e : D.Face) (he : e∈layer D (Q D) 0) :
      ∃ (f : Subscribers D) (i : Fin D.B),Ear D f.val i ∧ (L f).edges={i,N D i} ∧ (L f).ears={e} ∧ face D i=e:=by
    rw [←all_ears D span root] at he
    obtain ⟨f,_,h⟩:=Finset.mem_biUnion.mp he
    rcases (L f).shape with ⟨_,_,_,empty⟩|⟨i,s,edges,ear⟩
    · change e∈(L f).ears at h
      rw [empty] at h;exact (Finset.notMem_empty _ h).elim
    · change e∈(L f).ears at h
      rw [ear,Finset.mem_singleton] at h
      exact ⟨f,i,s,edges,h.symm ▸ ear,h.symm⟩
  obtain ⟨x,i,first,lx,ex,ix⟩:=source a (by rw [pair];simp)
  obtain ⟨y,j,second,ly,ey,jy⟩:=source b (by rw [pair];simp)
  have different : x≠y:=by
    rintro rfl
    exact ab (Finset.singleton_inj.mp (ex.symm.trans ey))
  exact ⟨⟨x,y,i,j,different,first,second,by rw [ix,jy,pair],fun e=>ab (ix.symm.trans (e.trans jy)),lx,ly⟩⟩

private theorem normal_pick (m : ℕ) [NeZero m] (hm : m=17 ∨ m=18) : ∀ s : Fin m,Disjoint ({0,1}:Finset (Fin m)) {s,s+1} →
    ∃ a b : Fin m,a≠b ∧ a∉({0,1}:Finset (Fin m))∪{s,s+1} ∧ b∉({0,1}:Finset (Fin m))∪{s,s+1} ∧
      (a=2 ∨ a+1=0) ∧ (b=s+2 ∨ b+1=s) := by
  have h17 : ∀ s : Fin 17,Disjoint ({0,1}:Finset (Fin 17)) {s,s+1} →
      ∃ a b : Fin 17,a≠b ∧ a∉({0,1}:Finset (Fin 17))∪{s,s+1} ∧ b∉({0,1}:Finset (Fin 17))∪{s,s+1} ∧
        (a=2 ∨ a+1=0) ∧ (b=s+2 ∨ b+1=s) := by native_decide
  have h18 : ∀ s : Fin 18,Disjoint ({0,1}:Finset (Fin 18)) {s,s+1} →
      ∃ a b : Fin 18,a≠b ∧ a∉({0,1}:Finset (Fin 18))∪{s,s+1} ∧ b∉({0,1}:Finset (Fin 18))∪{s,s+1} ∧
        (a=2 ∨ a+1=0) ∧ (b=s+2 ∨ b+1=s) := by native_decide
  rcases hm with rfl|rfl
  · exact h17
  · exact h18

theorem neighbor_edges_of_count {span : MixedSpan D} (A : TwoCuts D span) (hb : D.B=17 ∨ D.B=18) :
    ∃ a b : Fin D.B,a≠b ∧ a∉slots D A.i A.j ∧ b∉slots D A.i A.j ∧
      (a=N D (N D A.i) ∨ N D a=A.i) ∧ (b=N D (N D A.j) ∨ N D b=A.j) :=by
  let : NeZero D.B:=⟨by omega⟩
  have h1 : (1 : Fin D.B).val=1:=by rw [Fin.val_one'];rcases hb with h|h <;> rw [h]
  have h2 : (2 : Fin D.B).val=2:=by change 2%D.B=2;rcases hb with h|h <;> rw [h]
  have h12 : (1 : Fin D.B)+1=2:=Fin.ext (by rw [Fin.val_add,h1,h2];rcases hb with h|h <;> rw [h])
  let F:=fun u : Fin D.B=>path D A.i u.val
  have inj : Function.Injective F:=fun a b h=>Fin.ext (path_injOn D A.i (k:=D.B) le_rfl
    (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) h)
  let s : Fin D.B:=⟨delta D A.i A.j,(A.j-A.i).isLt⟩
  have eq : F s=A.j:=path_delta D A.i A.j
  have r0 : F 0=A.i:=by simp [F,path]
  have step (a : Fin D.B) : F (a+1)=N D (F a):=by
    have go : path D (F a) 1=F (a+1):=by
      apply Fin.ext
      rcases hb with hb|hb <;> simp only [F,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,h1,hb] <;> omega
    exact go.symm.trans (path_step D (F a) 0)
  have one : F 1=N D A.i:=by simpa only [zero_add,r0] using step 0
  have two : F 2=N D (N D A.i):=by simpa only [h12,one] using step 1
  have rs : F s=A.j:=eq
  have s1 : F (s+1)=N D A.j:=by rw [step,rs]
  have s2 : F (s+2)=N D (N D A.j):=by rw [←h12,←add_assoc,step,s1]
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at dis
  have firstSet (v : Fin D.B) : F v∈({A.i,N D A.i}:Finset _) ↔ v∈({0,1}:Finset (Fin D.B)):=by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rw [←one,←r0]
    simp only [inj.eq_iff]
  have secondSet (v : Fin D.B) : F v∈({A.j,N D A.j}:Finset _) ↔ v∈({s,s+1}:Finset (Fin D.B)):=by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rw [←s1,←rs]
    simp only [inj.eq_iff]
  obtain ⟨a,b,ab,aa,bb,ac,bc⟩:=normal_pick D.B hb s (Finset.disjoint_left.mpr (fun v va vb=>
    Finset.disjoint_left.mp dis ((firstSet v).mpr va) ((secondSet v).mpr vb)))
  have avoid (k : Fin D.B) (nk : k∉({0,1}:Finset (Fin D.B))∪{s,s+1}) : F k∉slots D A.i A.j:=by
    intro mem
    exact nk ((Finset.mem_union.mp mem).elim (fun m=>Finset.mem_union_left _ ((firstSet k).mp m))
      (fun m=>Finset.mem_union_right _ ((secondSet k).mp m)))
  refine ⟨F a,F b,inj.ne ab,avoid a aa,avoid b bb,?_,?_⟩
  · exact ac.imp (fun h=>(congrArg F h).trans two) (fun h=>(step a).symm.trans ((congrArg F h).trans r0))
  · exact bc.imp (fun h=>(congrArg F h).trans s2) (fun h=>(step b).symm.trans ((congrArg F h).trans rs))

theorem neighbor_edges {span : MixedSpan D} (A : TwoCuts D span) (hb : D.B=18) :
    ∃ a b : Fin D.B,a≠b ∧ a∉slots D A.i A.j ∧ b∉slots D A.i A.j ∧
      (a=N D (N D A.i) ∨ N D a=A.i) ∧ (b=N D (N D A.j) ∨ N D b=A.j) :=
  neighbor_edges_of_count D A (Or.inr hb)

theorem ordinary_source {span : MixedSpan D} (A : TwoCuts D span) (f : Subscribers D) (fx : f≠A.x) (fy : f≠A.y) :
    ∃ j : Fin D.B,face D j=f.val ∧ j∉slots D A.i A.j:=by
  let L:=lists D span
  rcases (L f).shape with ⟨j,eq,edges,_⟩|⟨j,h,_,er⟩
  · refine ⟨j,eq,?_⟩
    have mem : j∈(L f).edges:=by rw [edges];simp
    have dx:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span fx
    have dy:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span fy
    rw [A.lx] at dx
    rw [A.ly] at dy
    intro m
    exact (Finset.mem_union.mp m).elim (fun a=>Finset.disjoint_left.mp dx mem a) (fun b=>Finset.disjoint_left.mp dy mem b)
  · have mem : face D j∈layer D (Q D) 0:=(pure_iff D _).mp h.pure
    rw [A.original,Finset.mem_insert,Finset.mem_singleton] at mem
    have m : face D j∈(L f).ears:=by rw [er];simp
    have left : face D A.i∈(L A.x).ears:=(linked_iff D span A.x _).mpr ⟨A.first.pure,A.first.linked⟩
    have right : face D A.j∈(L A.y).ears:=(linked_iff D span A.y _).mpr ⟨A.second.pure,A.second.linked⟩
    exact (mem.elim (fun h=>Finset.disjoint_left.mp (Classification.B17Profile.Outer.SeventeenProfile.disjoint_ears D span fx) m (h.symm ▸ left))
      (fun h=>Finset.disjoint_left.mp (Classification.B17Profile.Outer.SeventeenProfile.disjoint_ears D span fy) m (h.symm ▸ right))).elim

end
end DiskCovering.N30.Lower.B18.TwoEars
