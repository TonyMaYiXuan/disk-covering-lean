module

public import DiskCovering.N25.Lower.B15.K9.Exterior.FanBook
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreFaces

@[expose] public section

/-! All additional triangles of a wheel with one omitted owner, in the
same physical frame as its true shell and boundary vertices. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WheelFaces
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FanBook DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

inductive Tag where
  | ordinary (i : Fin 9) (k : Nat)
  | chord (i : Fin 9) (k : Nat)
  | ear (p : Fin 15)
  | spoke (i : Fin 9)
  deriving DecidableEq, Inhabited

def tags : List Tag :=
  (List.finRange 9).flatMap (fun i => (List.range 4).flatMap (fun k =>
    [Tag.ordinary i k,Tag.chord i k])) ++ (List.finRange 15).map Tag.ear ++
    (List.finRange 9).map Tag.spoke

def Tag.sites (w : Word) : Tag → Finset (Fin 25)
  | .ordinary i k => {out (slot w i k),out (slot w i (k+1)),shell i}
  | .chord i k => {out (slot w i k),out (slot w i (k+2)),shell i}
  | .ear p => {out (prev p),out p,out (nextOuter p)}
  | .spoke i => {inner 9,shell i,shell (nextShell i)}

def Tag.valid (w : Word) (tip : Option (Fin 15)) : Tag → Bool
  | .ordinary i k => decide (k<w i ∧ tip≠some (slot w i k) ∧ tip≠some (slot w i (k+1)))
  | .chord i k => decide (k+2≤w i ∧ tip=some (slot w i (k+1)))
  | .ear p => decide (tip=some p)
  | .spoke _ => true

private theorem next_slot (w : Word) (i : Fin 9) (k : Nat) :
    nextOuter (slot w i k)=slot w i (k+1) := by
  apply Fin.ext
  simp only [nextOuter,slot,SupportOrder.NineExterior.Arc.point,Fin.val_mk]
  omega

private theorem prev_slot (w : Word) (i : Fin 9) (k : Nat) :
    prev (slot w i (k+1))=slot w i k := by
  apply Fin.ext
  simp only [prev,slot,SupportOrder.NineExterior.Arc.point,Fin.val_mk]
  omega

private theorem next_ne (p : Fin 15) : nextOuter p≠p := by
  intro eqn
  have h := congrArg Fin.val eqn
  have := p.isLt
  change (p.val+1)%15=p.val at h
  omega

private theorem prev_next (p : Fin 15) : nextOuter (prev p)=p := by
  apply Fin.ext
  have := p.isLt
  change ((p.val+14)%15+1)%15=p.val
  omega

variable {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}

def Spokes (T : SparseOriginal C w) : Prop :=
  ∀ i,VoronoiAdjacent C.center (T.site (inner 9)) (T.site (shell i))

private theorem shell_adj (i : Fin 9) :
    VoronoiAdjacent C.center (T.site (shell i)) (T.site (shell (nextShell i))) := by
  let f := T.boundary.outsideFace (T.edge i)
  have mem (v : Fin C.m) (h : v∈{T.site (out (fanEnd w i)),T.site (shell i),T.site (shell (nextShell i))}) :
      VoronoiCell C.center v f.witness :=
    f.witness_mem C.general_position.no_three v (by rw [T.original]; exact h)
  refine ⟨?_,f.witness,mem _ (by simp),mem _ (by simp)⟩
  intro eqn
  have h := congrArg Fin.val (T.site.injective eqn)
  have := i.isLt
  change 15+i.val=15+(i.val+1)%9 at h
  omega

def Tag.rim : Tag → Bool
  | .spoke _ => false
  | _ => true

theorem original (B : Book C T) (t : Tag) (spokes : t.rim=false → Spokes T) (ok : t.valid w B.mark=true) :
    Common C ((t.sites w).image T.site) := by
  cases t with
  | ordinary i k =>
    obtain ⟨len,l,r⟩ := of_decide_eq_true ok
    have a := B.kept i k len.le l
    have b := B.kept i (k+1) (by omega) r
    have edge := T.owner_adj (slot w i k)
    rw [next_slot] at edge
    simpa [Tag.sites] using DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.triangle edge b a.symm
  | chord i k =>
    obtain ⟨len,m⟩ := of_decide_eq_true ok
    have ab := next_ne (slot w i k)
    have bc := next_ne (slot w i (k+1))
    rw [next_slot] at ab bc
    have left := B.kept i k (by omega) (by rw [m]; exact fun h => ab (Option.some.inj h))
    have right := B.kept i (k+2) len (by rw [m]; exact fun h => bc (Option.some.inj h).symm)
    have edge := B.skip _ m
    change VoronoiAdjacent C.center (T.site (out (prev (slot w i (k+1)))))
      (T.site (out (nextOuter (slot w i (k+1))))) at edge
    rw [prev_slot,next_slot] at edge
    simpa [Tag.sites] using DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.triangle edge right left.symm
  | ear p =>
    have edge := B.skip p (of_decide_eq_true ok)
    have before := T.owner_adj (prev p)
    rw [prev_next] at before
    simpa [Tag.sites,prev] using DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.triangle before (T.owner_adj p) edge.symm
  | spoke i => simpa [Tag.sites] using DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.triangle (spokes rfl i) (shell_adj i) (spokes rfl (nextShell i)).symm

theorem rim_original (B : Book C T) (t : Tag) (rim : t.rim=true) (ok : t.valid w B.mark=true) :
    Common C ((t.sites w).image T.site) :=
  original B t (fun h => by rw [rim] at h; cases h) ok

def passes (w : Word) (tip : Option (Fin 15)) (v : Finset (Fin 25)) : Bool :=
  tags.any (fun t => t.valid w tip && decide (v⊆t.sites w))

theorem supports (B : Book C T) (spokes : Spokes T) (v : Finset (Fin 25))
    (ok : passes w B.mark v = true) : Common C (v.image T.site) := by
  obtain ⟨t,_,h⟩ := List.any_eq_true.mp ok
  obtain ⟨valid,sub⟩ := Bool.and_eq_true_iff.mp h
  have inc : v⊆t.sites w := of_decide_eq_true sub
  apply (original B t (fun _ => spokes) valid).of_subset
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨j,inc hj,rfl⟩

def fitsMark (w : Word) (tip : Option (Fin 15)) : Kind → Bool
  | .physical a b c => passes w tip {a,b,c}
  | .central a b c => passes w tip {inner a,inner b,inner c}
  | _ => true

theorem available (B : Book C T) (spokes : Spokes T) (k : Kind)
    (ok : fitsMark w B.mark k=true) : T.Available k := by
  cases k with
  | physical a b c => simpa [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SparseOriginal.Available] using supports B spokes {a,b,c} ok
  | central a b c => simpa [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SparseOriginal.Available] using supports B spokes {inner a,inner b,inner c} ok
  | isolated _ => trivial
  | adjacentOwners _ => trivial
  | outside _ => trivial
  | unitStep _ => trivial

/-- Check only the charged central sites against one actual pulled-back
face. This remains applicable to fillings with arbitrary shell chords. -/
def centralSet (f : Finset Nat) : Finset (Fin 25) :=
  (Finset.univ.filter (fun i : Fin 10 => i.val∈f)).image inner

def passesAt (w : Word) (tip : Option (Fin 15)) (cores : Finset (Finset Nat))
    (v : Finset (Fin 25)) : Bool :=
  tags.any (fun t => (t.rim && t.valid w tip) && decide (v⊆t.sites w)) ||
    cores.checkAny (fun f => decide (v⊆centralSet f))

theorem actualSupports (B : Book C T) (K : CoreLabels T) (v : Finset (Fin 25))
    (ok : passesAt w B.mark K.faces v = true) : Common C (v.image T.site) := by
  rcases Bool.or_eq_true_iff.mp ok with outer|central
  · obtain ⟨t,_,h⟩ := List.any_eq_true.mp outer
    obtain ⟨rimValid,sub⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨rim,valid⟩ := Bool.and_eq_true_iff.mp rimValid
    have sub' : v⊆t.sites w := of_decide_eq_true sub
    apply (rim_original B t rim valid).of_subset
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨j,sub' hj,rfl⟩
  · obtain ⟨f,hf,sub⟩ := (Finset.checkAny_eq_true _ _).mp central
    have h : v⊆centralSet f := of_decide_eq_true sub
    obtain ⟨face,belongs,rfl⟩ := Finset.mem_image.mp hf
    let P := Core.NineCore.Actual.coreParameters C K.params
    apply (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.central C T.boundary P belongs).of_subset
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (h hx)
    rw [K.binding]
    exact (Classification.GeneralCentralCoreActual.mem_transport C T.boundary P _ _).mpr
      ((K.mem_pull j face).mp (Finset.mem_filter.mp hj).2)

def actualFit (w : Word) (tip : Option (Fin 15)) (cores : Finset (Finset Nat)) : Kind → Bool
  | .physical a b c => passesAt w tip cores {a,b,c}
  | .central a b c => passesAt w tip cores {inner a,inner b,inner c}
  | _ => true

theorem actualAvailable (B : Book C T) (K : CoreLabels T) (k : Kind)
    (ok : actualFit w B.mark K.faces k=true) : T.Available k := by
  cases k with
  | physical a b c => simpa [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SparseOriginal.Available] using actualSupports B K {a,b,c} ok
  | central a b c => simpa [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SparseOriginal.Available] using actualSupports B K {inner a,inner b,inner c} ok
  | isolated _ => trivial
  | adjacentOwners _ => trivial
  | outside _ => trivial
  | unitStep _ => trivial

theorem spokes_of_neighbors {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (hB : C.boundary.count=15) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (rev : Bool)
    (full : Core.NineCore.Actual.neighbors C D P=Finset.range 9) :
    Spokes (actualBook C D P hB m rev) := by
  classical
  intro i
  let j := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i
  have hm : j.val∈Core.NineCore.Actual.neighbors C D P := by rw [full]; exact Finset.mem_range.mpr j.isLt
  obtain ⟨v,hv,hj⟩ := Finset.mem_image.mp hm
  have vj : v=j := Fin.ext hj
  subst v
  have adj : Core.NineCore.Actual.graph C D P 9 (Core.NineCore.shellVertex j) := (Finset.mem_filter.mp hv).2
  change VoronoiAdjacent C.center (Core.NineCore.Actual.label C D P 9)
    (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex j)) at adj
  rw [Core.NineCore.Actual.label_shell] at adj
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.supports C D P hB m) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.orientation m rev)
  change VoronoiAdjacent C.center
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB a (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.siteIndex m (inner 9)))
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB a (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.siteIndex m (shell i)))
  rw [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.inner_index,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site_inner,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.shell_index,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site_shell]
  exact adj

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WheelFaces
