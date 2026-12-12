module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill
open DiskCovering.Geometry.Basic (length)
open K9.LeafNineTariff K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain
open DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows (triples)

def rim : List Edge := (List.range 10).map (fun i=>(i,(i+1)%10))
def kind (t : Triangle) : ℕ := if max t.1 (max t.2.1 t.2.2)<10 then 0
  else if 10∈[t.1,t.2.1,t.2.2] then (if 11∈[t.1,t.2.1,t.2.2] then 3 else 1) else 2
def limit (k : ℕ) := if k=0 ∨ k=3 then 2 else 4
def seen (s : Faces) := s.flatMap oriented
def required (s : Faces) : List Edge:=
  let used:=seen s
  (rim++used.filterMap (fun e=>if e∈rim then none else some e.swap)).filter (fun e=>decide (e∉used))

def nextRows (e : Edge) : Faces:= (List.range 12).filterMap (fun j=>
  if e.1≠e.2 ∧ j≠e.1 ∧ j≠e.2 then some (K9.LeafNineWords.normalize (e.1,e.2,j)) else none)

def admissible (s : Faces) (t : Triangle) : Bool:=
  let es:=seen s
  (oriented t).all (fun e=>decide (e∉es ∧ e.swap∉rim)) &&
    decide ((s.filter (fun u=>kind u==kind t)).length<limit (kind t))

def options (s : Faces) (e : Edge) := (nextRows e).filter (admissible s)

def smallest (s : Faces) (head : Edge) : List Edge→Edge
  | []=>head
  | e::es=>if (options s head).length≤1 then head else
    smallest s (if (options s e).length<(options s head).length then e else head) es

private theorem smallest_mem (s : Faces) (a : Edge) (es : List Edge) : smallest s a es∈a::es:=by
  induction es generalizing a with
  | nil=>simp [smallest]
  | cons e rest ih=>
    simp only [smallest]
    split
    · simp
    · split
      · have h:=ih e
        exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp (ih a) with eq|mem
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

def search : ℕ→Faces→Bool
  | 0,s=>if (required s).isEmpty then decide (normalized s∈models) else true
  | n+1,s=>match required s with
    | []=>true
    | e::es=>(options s (smallest s e es)).all (fun t=>search n (t::s))

/-- The finite disk is used through cardinalities and directed incidences. Every nonempty
subfamily has an actual free edge, including subfamilies disjoint from a partial disk. -/
structure Disk (A : Finset Triangle) : Prop where
  rows : ∀t∈A,t∈triples
  card : A.card=12
  capacity : ∀k,(A.filter (fun t=>kind t=k)).card≤limit k
  unique : ∀t∈A,∀u∈A,∀e∈oriented t,e∈oriented u→t=u
  border : ∀e,e∈rim ↔ (∃t∈A,e∈oriented t) ∧ ¬∃t∈A,e.swap∈oriented t
  free : ∀B⊆A,B.Nonempty→∃t∈B,∃e∈oriented t,¬∃u∈B,e.swap∈oriented u

private theorem row_on {t : Triangle} (row : t∈triples) {e : Edge} (use : e∈oriented t) : t∈nextRows e:=by
  have finite : triples.all (fun t=>(oriented t).all (fun e=>decide (t∈nextRows e)))=true:=by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp finite t row) e use)

theorem needed {A : Finset Triangle} (D : Disk A) {s : Faces} (on : ∀t∈s,t∈A)
    {e : Edge} (need : e∈required s) : ∃t∈A,e∈oriented t ∧ t∉s:=by
  obtain ⟨m,missing⟩:=List.mem_filter.mp need
  have unused:=of_decide_eq_true missing
  have present : ∃t∈A,e∈oriented t:=by
    rcases List.mem_append.mp m with boundary|neighbor
    · exact ((D.border e).mp boundary).1
    · obtain ⟨rev,used,eq⟩:=List.mem_filterMap.mp neighbor
      by_cases exterior:rev∈rim
      · simp [exterior] at eq
      · have same:rev.swap=e:=by simpa [exterior] using eq
        obtain ⟨f,fm,revAt⟩:=List.mem_flatMap.mp used
        by_contra no
        exact exterior ((D.border rev).mpr ⟨⟨f,on f fm,revAt⟩,by simpa only [same] using no⟩)
  obtain ⟨t,tm,use⟩:=present
  exact ⟨t,tm,use,fun old=>unused (List.mem_flatMap.mpr ⟨t,old,use⟩)⟩

private theorem extend {A : Finset Triangle} (D : Disk A) {s : Faces} (on : ∀t∈s,t∈A)
    (nd : s.Nodup) {t : Triangle} (tm : t∈A) (fresh : t∉s) {e : Edge} (hit : e∈oriented t) :
    t∈options s e:=by
  apply List.mem_filter.mpr
  refine ⟨row_on (D.rows t tm) hit,?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro k km
    apply decide_eq_true
    constructor
    · intro old
      obtain ⟨u,um,ue⟩:=List.mem_flatMap.mp old
      exact fresh ((D.unique t tm u (on u um) k km ue).symm ▸ um)
    · intro out
      exact ((D.border k.swap).mp out).2 ⟨t,tm,by simpa using km⟩
  · apply decide_eq_true
    let F:=s.filter (fun u=>kind u==kind t)
    let G:=A.filter (fun u=>kind u=kind t)
    have hf:F.Nodup:=nd.filter _
    have proper:F.toFinset⊂G:=by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro u hu
        obtain ⟨um,ok⟩:=List.mem_filter.mp (List.mem_toFinset.mp hu)
        exact Finset.mem_filter.mpr ⟨on u um,beq_iff_eq.mp ok⟩
      · intro eq
        have old:t∈F.toFinset:=eq ▸ Finset.mem_filter.mpr ⟨tm,rfl⟩
        exact fresh (List.mem_filter.mp (List.mem_toFinset.mp old)).1
    have h:=Finset.card_lt_card proper
    rw [List.toFinset_card_of_nodup hf] at h
    exact lt_of_lt_of_le h (D.capacity _)

theorem complete_frontier {A : Finset Triangle} (D : Disk A) {s : Faces}
    (on : ∀t∈s,t∈A) (closed : required s=[]) : A⊆s.toFinset:=by
  by_contra bad
  obtain ⟨v,vm,off⟩:=Finset.not_subset.mp bad
  let B:=A\s.toFinset
  obtain ⟨f,fo,e,fe,no⟩:=D.free B Finset.sdiff_subset ⟨v,Finset.mem_sdiff.mpr ⟨vm,off⟩⟩
  have fm: f∈A:=(Finset.mem_sdiff.mp fo).1
  have fresh:e∉seen s:=by
    intro seen
    obtain ⟨u,um,atU⟩:=List.mem_flatMap.mp seen
    exact (Finset.mem_sdiff.mp fo).2 (List.mem_toFinset.mpr ((D.unique f fm u (on u um) e fe atU).symm ▸ um))
  have inlist:e∈required s:=by
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true fresh⟩
    by_cases rev:∃t∈A,e.swap∈oriented t
    · obtain ⟨u,um,ue⟩:=rev
      have held:u∈s.toFinset:=by
        by_contra outside
        exact no ⟨u,Finset.mem_sdiff.mpr ⟨um,outside⟩,ue⟩
      have internal:e.swap∉rim:=fun exterior=>((D.border e.swap).mp exterior).2 ⟨f,fm,by simpa using fe⟩
      exact List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨e.swap,
        List.mem_flatMap.mpr ⟨u,List.mem_toFinset.mp held,ue⟩,by simp [internal]⟩))
    · exact List.mem_append.mpr (Or.inl ((D.border e).mpr ⟨⟨f,fm,fe⟩,rev⟩))
  simp only [closed,List.not_mem_nil] at inlist

private theorem sound_at {A : Finset Triangle} (D : Disk A) (fuel : ℕ) (s : Faces)
    (nd : s.Nodup) (on : ∀t∈s,t∈A) (total : s.length+fuel=12) (ok : search fuel s=true) :
    ∃L : Faces,(∀t∈L,t∈A) ∧ normalized L∈models:=by
  induction fuel generalizing s with
  | zero=>
    have full (v : Triangle) (vm : v∈A) : v∈s:=by
      have sub:s.toFinset⊆A:=fun u hu=>on u (List.mem_toFinset.mp hu)
      have eq:=Finset.eq_of_subset_of_card_le sub (by rw [D.card,List.toFinset_card_of_nodup nd];omega)
      exact List.mem_toFinset.mp (eq ▸ vm)
    have closed:required s=[]:=by
      cases eq:required s with
      | nil=>rfl
      | cons e es=>
        obtain ⟨t,tm,_,fresh⟩:=needed D on (e:=e) (by simp [eq])
        exact (fresh (full t tm)).elim
    exact ⟨s,on,by simpa [search,closed] using ok⟩
  | succ n ih=>
    cases h:required s with
    | nil=>
      have sub:=complete_frontier D on h
      have cards:=Finset.card_le_card sub
      rw [D.card,List.toFinset_card_of_nodup nd] at cards
      omega
    | cons e es=>
      let k:=smallest s e es
      obtain ⟨t,tm,used,new⟩:=needed D on (e:=k) (by rw [h];exact smallest_mem s e es)
      have child:=List.all_eq_true.mp (show (options s k).all (fun t=>search n (t::s))=true by simpa [search,h,k] using ok)
        t (extend D on nd tm new used)
      apply ih (t::s) (List.nodup_cons.mpr ⟨new,nd⟩) _ (by simp;omega) child
      intro a ha
      rcases List.mem_cons.mp ha with rfl|old
      · exact tm
      · exact on _ old

set_option maxRecDepth 200000 in
private theorem checked : search 12 []=true:=by native_decide

theorem recover {A : Finset Triangle} (D : Disk A) : ∃L : Faces,(∀t∈L,t∈A) ∧ normalized L∈models:=
  sound_at D 12 [] (by simp) (by simp) rfl checked

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill
