module

public import DiskCovering.N30.Lower.B17.Base16.Geometry126
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open Root (radius radius_lt_upperRadius)
open DiskCovering.N30.Lower.B16.LongCells.Eight (left right)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {a : Fin D.B} {k : ℕ}
variable (G : Classification.ThreeEdge.Cut D a (path D a k)) (y : Fin D.m)

def Subscribes (b : Mask) (x : Fin D.m) := ∀i : Fin 6,b.val.testBit i.val=true ↔
  i.val≤k ∧ VoronoiAdjacent D.center x (owner D a i.val)

theorem subscriptions (x : Fin D.m) : ∃ b : Mask,Subscribes D (a:=a) (k:=k) b x:=by
  obtain ⟨b,raw⟩:=encode ((Finset.univ : Finset (Fin 6)).filter
    (fun i=>i.val≤k ∧ VoronoiAdjacent D.center x (owner D a i.val)))
  exact ⟨b,fun i=>by simpa using raw i⟩

theorem mask_width {b : Mask} {x : Fin D.m} (hb : D.B=16) (hn : D.m≤30) (_hk : k≤5) (int : x∈D.interiorSites)
    (read : Subscribes D (a:=a) (k:=k) b x) : intervals k b=true:=by
  apply List.all_eq_true.mpr
  intro i _
  by_cases hi : b.val.testBit i.val=true
  · obtain ⟨ik,adj⟩:=(read i).mp hi
    simp only [hi,Bool.not_true,Bool.false_or,decide_eq_true ik,Bool.true_and]
    apply List.all_eq_true.mpr
    intro j _
    by_cases hj : b.val.testBit j.val=true
    · obtain ⟨jk,other⟩:=(read j).mp hj
      have span:=Classification.ShortCaps.common_three D hb hn (D.rho_lt.trans radius_lt_upperRadius) int adj other
      have bound : j.val ≤ i.val+3:=by
        by_contra! fail
        rw [owner_delta D a hb (by omega : i.val≤j.val) (by omega)] at span
        omega
      simp [hj,bound]
    · simp [Bool.eq_false_iff.mpr hj]
  · simp [Bool.eq_false_iff.mpr hi]

structure Reading (r : Raw) : Prop where
  inside : y∈Classification.ThreeEdge.insideSites D G
  contact : ∀ (u v : Vertex),u∈live k → v∈live k →
    (wire r u v=true ↔ VoronoiAdjacent D.center (label D G y u) (label D G y v))

theorem contact {r : Raw} (out : Boundary D a k) (ear : r.ear=out.ear) (hb : D.B=16) (_hk : k≤5)
    (L : Subscribes D (a:=a) (k:=k) r.left G.p) (I : Subscribes D (a:=a) (k:=k) r.center y)
    (R : Subscribes D (a:=a) (k:=k) r.right G.s) (inner : y∈Classification.ThreeEdge.insideSites D G)
    (f : D.Face) (face : f.val={y,G.p,G.s}) : Reading D G y r:=by
  refine ⟨inner,?_⟩
  intro u v ui vi
  have small {j : Vertex} (h : j∈live k) (lo : j.val<6) : j.val≤k:=by
    rcases (Finset.mem_filter.mp h).2 with a|a <;> omega
  have bit {j h : Vertex} (hj : j.val<6) (hh : 6≤h.val) (jk : j.val≤k) :
      hit (r.flap h) j=true ↔ VoronoiAdjacent D.center (label D G y h) (owner D a j.val):=by
    let i:Fin 6:=⟨j.val,hj⟩
    rcases inner_slots h with no|rfl|rfl|rfl
    · omega
    · simpa [hit,Raw.flap,label,i,jk] using L i
    · simpa [hit,Raw.flap,label,i,jk] using I i
    · simpa [hit,Raw.flap,label,i,jk] using R i
  by_cases su : u.val<6 <;> by_cases sv : v.val<6
  · simpa [wire,label,su,sv,ear] using out.read u v (small ui su) (small vi sv)
  · rw [wire,ite_eq_left su,ite_eq_right sv,bit su (by omega) (small ui su)]
    simp only [label,ite_eq_left su]
    exact ⟨fun h=>h.symm,fun h=>h.symm⟩
  · rw [wire,ite_eq_right su,ite_eq_left sv,bit sv (by omega) (small vi sv)]
    simp only [label,ite_eq_left sv]
  · have inj:=injective D G y hb inner
    have mem {j : Vertex} (big : ¬j.val<6) : label D G y j∈f.val:=by
      rw [face]
      rcases inner_slots j with no|rfl|rfl|rfl <;> first | omega | simp [label]
    simp only [wire,ite_eq_right su,ite_eq_right sv,decide_eq_true_eq]
    exact ⟨fun ne=>Classification.ShortCaps.original_pair D (inj.ne ne) (mem su) (mem sv),fun h e=>h.1 (congrArg _ e)⟩

theorem raw_graph (hn : D.m≤30) (hb : D.B=16) (size : k=4 ∨ k=5)
    (few : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1) (only : (Classification.ThreeEdge.insideSites D G).card=1)
    (inner : y∈Classification.ThreeEdge.insideSites D G) (f : D.Face) (face : f.val={y,G.p,G.s}) :
    ∃ r : Raw,Reading D G y r ∧ holds k r=true:=by
  have hk : k≤5:=by omega
  obtain ⟨e⟩:=owner_edges D a hb hk few
  obtain ⟨l,L⟩:=subscriptions D (a:=a) (k:=k) G.p
  obtain ⟨c,I⟩:=subscriptions D (a:=a) (k:=k) y
  obtain ⟨b,R⟩:=subscriptions D (a:=a) (k:=k) G.s
  let r:Raw:=⟨e.ear,l,c,b⟩
  have H:=contact D G y (r:=r) e rfl hb hk L I R inner f face
  have wl:=mask_width D hb hn hk G.p_inside L
  have wi:=mask_width D hb hn hk (Finset.mem_filter.mp inner).1 I
  have wr:=mask_width D hb hn hk G.s_inside R
  have lk : hit l 0=true:=(L 0).mpr ⟨Nat.zero_le _,G.left.symm⟩
  let t : Fin 6:=⟨k,by omega⟩
  have right:= (R t).mpr ⟨le_rfl,G.right⟩
  have kv : (k:Vertex).val=k:=Nat.mod_eq_of_lt (by omega : k<9)
  have rk : hit b (k:Vertex)=true:=by simpa only [hit,kv,t] using right
  have ve : (7:Vertex)∈live k:=by simp [live]
  have source {u : Vertex} (hu : u∈live k) : (live k).filter (fun j=>wire r u j)=links D G y u:=by
    ext j
    simp only [links,Finset.mem_filter]
    exact and_congr_right (fun hj=>H.contact u j hu hj)
  have both {u v : Vertex} (hu : u∈live k) (hv : v∈live k) : common k r u v=cofaces D G y u v:=by
    ext i
    simp only [common,cofaces,links,Finset.mem_inter,Finset.mem_filter,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨hm,ul,vl⟩
      exact ⟨⟨hm,(H.contact u i hu hm).mp ul⟩,hm,(H.contact v i hv hm).mp vl⟩
    · rintro ⟨⟨hm,ul⟩,_,vl⟩
      exact ⟨hm,(H.contact u i hu hm).mpr ul,(H.contact v i hv hm).mpr vl⟩
  have d:=degree D G y hk only inner
  have min : 4≤((live k).filter (fun i=>wire r 7 i)).card:=by simpa only [source ve] using d
  refine ⟨r,H,?_⟩
  simp only [holds,Bool.and_eq_true_iff,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨e.limit,wl⟩,wi⟩,wr⟩,lk⟩,rk⟩,min⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro i _
    by_cases livei : i∈live k
    · by_cases adj : wire r 7 i=true
      · have card:=inner_pair D G y hb hk only inner i ((H.contact 7 i ve livei).mp adj)
        simpa [livei,adj,both ve livei] using card
      · simp [Bool.eq_false_iff.mpr adj]
    · simp [livei]
  · apply List.all_eq_true.mpr
    intro i _
    by_cases ik : i.val<k
    · have h0 : (i.val:Vertex).val=i.val:=Nat.mod_eq_of_lt (by omega : i.val<9)
      have h1 : ((i.val+1:ℕ):Vertex).val=i.val+1:=Nat.mod_eq_of_lt (by omega : i.val+1<9)
      have hadd : ((i.val+1:ℕ):Vertex)=(i.val:Vertex)+1:=by push_cast;rfl
      have left : (i.val:Vertex)∈live k:=by simp [live,h0,ik.le]
      have next : (i.val:Vertex)+1∈live k:=by
        simp only [←hadd,live,Finset.mem_filter,Finset.mem_univ,true_and,h1]
        exact Or.inl (by omega)
      simpa [ik,both left next] using boundary_pair D G y hb hk only inner i.val ik
    · simp [ik]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} {m : ℕ}
variable (R : Ring D a x m) (rev : Bool) (hb : D.B=16)

def along (k : ℕ) := order R rev ⟨k%R.K,Nat.mod_lt _ (by have :=R.size;omega)⟩
def phase (k : ℕ) : Fin 16 := ∑j∈Finset.range k,(steps R (along R rev j):Fin 16)
def signedBase (s : Fin R.K) : Fin 16:=
  if rev then 3+(Fin.cast hb a)-(Fin.cast hb (R.base (finRotate R.K s)))
  else Fin.cast hb (R.base s)-Fin.cast hb a

theorem along_mark : along R rev 4=R.mark:=by
  have small : 4<R.K:=by have :=R.size;omega
  have e : (⟨4%R.K,Nat.mod_lt _ (by omega)⟩ : Fin R.K)=four R:=Fin.ext (Nat.mod_eq_of_lt small)
  exact (congrArg (order R rev) e).trans (at_four R rev)

theorem along_next (k : ℕ) :
    if rev then finRotate R.K (along R rev (k+1))=along R rev k
    else along R rev (k+1)=finRotate R.K (along R rev k):=by
  let : NeZero R.K:=⟨by have :=R.size;omega⟩
  have wrap (i : Fin R.K) : finRotate R.K i=i+1:=by
    rw [finRotate_apply]
  have val (k : ℕ) : (⟨k%R.K,Nat.mod_lt _ (NeZero.pos _)⟩:Fin R.K)=(k:Fin R.K):=by simp [Fin.ext_iff]
  cases rev <;> dsimp only [along,order] <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,val,Nat.cast_add,Nat.cast_one,wrap,Equiv.coe_fn_mk] <;> abel

theorem owner_phase (u : Fin D.B) (k : ℕ) : Fin.cast hb (path D u k)=Fin.cast hb u+(k:Fin 16):=by
  apply Fin.ext
  change ((finRotate D.B)^[k] u).val=_
  rw [finRotate_iterate_val,Fin.val_add]
  simp only [hb,Fin.val_cast,Fin.coe_natCast_eq_mod,Nat.add_mod_mod]

theorem base_phase (s : Fin R.K) :
    Fin.cast hb (R.base (finRotate R.K s))=Fin.cast hb (R.base s)+(steps R s:Fin 16):=by
  rw [R.next,owner_phase];rfl

theorem signed_step (k : ℕ) : signedBase R rev hb (along R rev (k+1))=
    signedBase R rev hb (along R rev k)+(steps R (along R rev k):Fin 16):=by
  have adj:=along_next R rev k
  cases rev
  · change along R false (k+1)=finRotate R.K (along R false k) at adj
    simp only [signedBase,Bool.false_eq_true,ite_false,adj,base_phase R hb]
    abel
  · change finRotate R.K (along R true (k+1))=along R true k at adj
    simp only [signedBase,ite_true,adj,base_phase R hb]
    abel

theorem signed_start (side : m=1 ∨ m=2) (k : ℕ) :
    signedBase R rev hb (along R rev k)=phase R rev k-phase R rev 4:=by
  have read (j : ℕ) : signedBase R rev hb (along R rev j)=
      signedBase R rev hb (along R rev 0)+phase R rev j:=by
    induction j with
    | zero=>simp [phase]
    | succ j ih=>rw [signed_step,ih];simp [phase,Finset.sum_range_succ,add_assoc]
  have at0 : signedBase R rev hb R.mark=0:=by
    cases rev
    · simp [signedBase,R.start]
    · simp only [signedBase,ite_true]
      rw [base_phase R hb,R.start,step_count R side,R.value]
      simp only [Nat.cast_add,Nat.cast_ofNat]
      abel
  have origin:=read 4
  rw [along_mark,at0] at origin
  rw [read]
  linear_combination -origin

structure Numbering where
  labels : ℕ→Fin R.K
  word : List ℕ
  index : Fin 73
  start : labels 4=R.mark
  direction : ∀j : ℕ,if rev then finRotate R.K (labels (j+1))=labels j else labels (j+1)=finRotate R.K (labels j)
  base : ∀j,signedBase R rev hb (labels j)=phase R rev j-phase R rev 4
  digits : ∀i : Fin R.K,word[i.val]?=some (R.count (labels i.val))
  selected : Fits word (key index)
  blocked : Impossible index

theorem numbering (side : m=1 ∨ m=2) : ∃ N : Numbering R rev hb,N.word=runWord R rev:=by
  obtain ⟨i,hit,no⟩:=ring_row R rev
  refine ⟨⟨along R rev,runWord R rev,i,along_mark R rev,along_next R rev,signed_start R rev hb side,?_,hit,no⟩,rfl⟩
  intro k
  unfold runWord
  rw [getElem?_pos _ _ (by simp),List.getElem_ofFn]
  rw [along]
  exact congrArg (fun j=>some (R.count (order R rev j))) (Fin.ext (Nat.mod_eq_of_lt k.isLt).symm)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
