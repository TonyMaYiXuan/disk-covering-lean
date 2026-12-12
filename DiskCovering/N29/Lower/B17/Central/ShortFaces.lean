module

public import DiskCovering.N29.Lower.B17.Central.Chord
public import DiskCovering.N29.Lower.B17.Central.CatalogExit
meta import DiskCovering.N29.Lower.B17.Central.Chord
meta import DiskCovering.N29.Lower.B17.Central.CatalogExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow FaceSet PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped BigOperators
def allowed (i j : Fin 12) : Prop := i≠j ∧ ∀ (x y : Fin 10),i.val=x.val → j.val=y.val → Chord.close x y
instance (i j : Fin 12) : Decidable (allowed i j) := by unfold allowed Chord.close;infer_instance
def shellSite (i : Fin 10) : Fin 12 := Fin.castAdd 2 i
def edgeTrace (es : FaceSet 12) (i : Fin 10) : List Nat→Bool
  | []=>true
  | k::ks=>decide (({shellSite i,shellSite (slot i k)}:Finset (Fin 12))∈es) && edgeTrace es (slot i k) ks
def cuts := [1,2,3].flatMap (fun a : Nat=>[1,2,3].flatMap (fun b=>[1,2,3].flatMap (fun c=>
  ([1,2,3].map (fun d=>[a,b,c,d])).filter (fun ks=>decide (ks.sum=10)))))
def noQuadrilateral (es : FaceSet 12) :=
  (List.finRange 10).all fun i=>cuts.all fun ks=> !edgeTrace es i ks
theorem actualCuts : cuts.length=10 ∧ cuts.all (fun ks=>decide (ks.sum=10 ∧ ks.length=4 ∧ ∀ k∈ks,k≤3))=true := by native_decide

def admissible : FaceSet 12 := Catalog.triples.toFinset.filter (fun f=>∀ i∈f,∀ j∈f,i≠j→allowed i j)
def possibleEdges : FaceSet 12 := (Finset.univ.powersetCard 2).filter (fun e=>∀ i∈e,∀ j∈e,i≠j→allowed i j)
theorem model_window : possibleEdges.card=51 ∧ admissible.card=100 ∧
    Catalog.patterns.toList.all (fun word=>decide (Catalog.unpack word⊆admissible ∧ Catalog.skeleton (Catalog.unpack word)⊆possibleEdges ∧ noQuadrilateral (Catalog.skeleton (Catalog.unpack word))=true))=true := by native_decide
theorem all_triples : Catalog.triples.toFinset=(Finset.univ:Finset (Fin 12)).powersetCard 3 := by native_decide

open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {hb : (positiveOwners d).card=17}

private theorem realizePatch (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10)
    {v o : Fin 10→Fin n} (lab : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (third : InnerThirds D.labels.1 Q v) (inc : RingIncidence D.labels.1 Q v) :
    ∃ P' : ShellPatch (positiveOwners d) Q D.labels.1,∃ sz : P'.size=10,
      ∀ i : Fin 10,P'.vertices (finCongr sz.symm i)=v i := by
  choose x xq obs using third
  have q (i : Fin 10) : v i∈Q := (Finset.mem_filter.mp (lab.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  let patch : ShellPatch (positiveOwners d) Q D.labels.1 :=
    { size:=10,size_ge:=by decide,vertices:=⟨v,lab.1⟩,vertex_set:=lab.2.1,
      inside:=fun j=>{v j,v (finRotate 10 j),x j},
      inside_mem:=fun j=>Finset.mem_filter.mpr ⟨obs j,by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨q j,q (finRotate 10 j),xq j⟩⟩,
      inside_edge:=fun _=>by simp,
      supporter:=o,genuine_owner:=lab.2.2.1,outside:=lab.2.2.2,incidence:=inc,
      face_count:=by simpa only [hs] using P.face_count,edge_count:=by simpa only [hs] using P.edge_count }
  exact ⟨patch,rfl,fun _=>rfl⟩

def Flag (fs es : FaceSet 12) : Prop := ∀ i j k : Fin 12,({i,j}:Finset (Fin 12))∈es→
    ({j,k}:Finset (Fin 12))∈es→({k,i}:Finset (Fin 12))∈es→({i,j,k}:Finset (Fin 12))∈fs
theorem actual_flag {P : ShellPatch (positiveOwners d) Q D.labels.1} (L : Labels D Q P hb) : Flag L.faces L.edges := by
  intro i j k a b c
  have link {i j : Fin 12} (e : ({i,j}:Finset (Fin 12))∈L.edges) : L.core j∈neighbors D.labels.1 (L.core i) :=
    mem_neighbors.mpr (by simpa using (Finset.mem_filter.mp e).2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using original_three D (link a) (link b) (link c)⟩

def OriginalShellAngles {P : ShellPatch (positiveOwners d) Q D.labels.1} (L : Labels D Q P hb) :=
  ∃ a : Lifts 10,NineGeometry d (fun i=>L.core (shellSite i)) a ∧
    (∀ i,3349/10000≤length (d (L.core (shellSite i)))) ∧ ∀ i,|(a i).val|≤82/100

def TenRoute (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) : Prop := ∃ (P : ShellPatch (positiveOwners d) Q D.labels.1) (L : Labels D Q P hb),
    P.size=10 ∧ OriginalShellAngles L ∧ L.faces.card=12 ∧ L.edges.card=23 ∧ L.faces⊆admissible ∧ L.edges⊆possibleEdges ∧
    Flag L.faces L.edges ∧ noQuadrilateral L.edges=true ∧ ((∃ k p,Catalog.agrees L k p ∧ Catalog.RealizedShape L cover k p) ∨ Catalog.Missing L)

theorem real_short (D : PhysicalDiagram d mark r) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) (hn : n=29) (hs : P.size=10)
    (q : Q.card=12) (entire : Q=Finset.univ \ positiveOwners d) : TenRoute D Q hb M.covering := by
  obtain ⟨v,o,a,lab,geom,_,third,inc,_⟩:=original_with_oriented_incidence D A cap (by omega) (P.size_eq.symm.trans hs)
  obtain ⟨R,sz,real⟩:=realizePatch P hs lab third inc
  obtain ⟨L,count,edgeCount,path⟩:=Catalog.from_original D M.covering R hb hn sz q entire
  have at_rim {i : Fin 12} {x : Fin 10} (id : i.val=x.val) : L.core i=v x := by
    let j:=finCongr sz.symm x
    have e : i=L.slot j := Fin.ext id
    rw [e];exact (L.shell_at j).trans (real x)
  have restrict {i j : Fin 12} (diff : i≠j) (edge : L.core j∈neighbors D.labels.1 (L.core i)) : allowed i j := by
    refine ⟨diff,fun x y hx hy=>?_⟩
    rw [at_rim hx,at_rim hy] at edge
    exact Chord.short M W cap lab geom (by omega) edge
  have triangle {f : Finset (Fin 12)} (h : f∈L.faces) : f∈admissible := by
    have orig:=(Finset.mem_filter.mp h).2
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [all_triples]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using (D.incidences.faces (f.map L.core) orig).1⟩
    · intro i mi j mj ne
      exact restrict ne (adjacent_of_face orig (L.core.injective.ne ne)
        (Finset.mem_map.mpr ⟨i,mi,rfl⟩) (Finset.mem_map.mpr ⟨j,mj,rfl⟩))
  have oneEdge {e : Finset (Fin 12)} (h : e∈L.edges) : e∈possibleEdges := by
    have orig:=(Finset.mem_filter.mp h).2
    obtain ⟨f,m,inc⟩:=Finset.mem_biUnion.mp orig
    obtain ⟨sub,two⟩:=Finset.mem_powersetCard.mp inc
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using two⟩,?_⟩
    intro i mi j mj ne
    exact restrict ne (adjacent_of_face m (L.core.injective.ne ne)
      (sub (Finset.mem_map.mpr ⟨i,mi,rfl⟩)) (sub (Finset.mem_map.mpr ⟨j,mj,rfl⟩)))
  have noFour : noQuadrilateral L.edges=true := by
    apply List.all_eq_true.mpr;intro i _
    apply List.all_eq_true.mpr;intro ks member
    obtain ⟨turn,steps,locals⟩:=of_decide_eq_true (List.all_eq_true.mp actualCuts.2 ks member)
    have lift' (j : Fin 10) (ls : List Nat) (ok : edgeTrace L.edges j ls=true) : Chord.trace D.labels.1 v j ls := by
      induction ls generalizing j with
      | nil => trivial
      | cons k ls ih =>
        obtain ⟨prev,next⟩:=Bool.and_eq_true_iff.mp ok
        have raw:= (Finset.mem_filter.mp (of_decide_eq_true prev)).2
        have pair : L.core (shellSite (slot j k))∈neighbors D.labels.1 (L.core (shellSite j)) :=
          mem_neighbors.mpr (by simpa using raw)
        have left : L.core (shellSite j)=v j := at_rim rfl
        have right : L.core (shellSite (slot j k))=v (slot j k) := at_rim rfl
        rw [left,right] at pair
        exact ⟨pair,ih _ next⟩
    cases test : edgeTrace L.edges i ks
    · rfl
    · exact (Chord.no_winding_four M W cap lab geom i ks turn steps locals (lift' i ks test)).elim
  have named : (fun i : Fin 10=>L.core (shellSite i))=v:=funext (fun i=>at_rim (show (shellSite i).val=i.val from rfl))
  have radii (i : Fin 10) : 3349/10000≤length (d (v i)) := by
    have z:=shell_lower D M.covering W (lab.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
    norm_num [Root.cap] at cap
    linarith only [z,cap]
  have pos (i : Fin 10) : 0<length (d (v i)):=lt_of_lt_of_le (by norm_num : (0:ℝ)<3349/10000) (radii i)
  have turn : OriginalShellAngles L := by
    refine ⟨a,named.symm ▸ geom,?_,step_limit (D:=D) M W cap lab geom pos⟩
    intro i
    rw [show L.core (shellSite i)=v i from at_rim rfl]
    exact radii i
  exact ⟨R,L,sz,turn,count,edgeCount,fun _ h=>triangle h,fun _ h=>oneEdge h,actual_flag L,noFour,path⟩
end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
