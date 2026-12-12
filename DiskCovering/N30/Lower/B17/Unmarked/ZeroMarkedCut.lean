module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutWords
public import DiskCovering.N30.Lower.B18.Caps.Quad.Outer
public import DiskCovering.N30.Lower.B18.Caps.Quad.Blocks
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroMarkedCut
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B18.Planar.B18Actual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Model.ZeroCutWords Rings.RingMesh
open Classification.EighteenFan.OuterPairs
open B15.PositiveCells.ShellFan (shellAt path_add)
open scoped BigOperators Fin.NatCast
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- On an original one-ear disk, if a boundary occurrence of the pure face lies
on the cut arc, every boundary face of its complementary arc is an ordinary SOO. -/
theorem ordinary (ear : ears D=1) {i : Fin M.diagram.B} {m : ℕ} (hm : m≤M.diagram.B)
    (W : Classification.ThreeEdge.Cut D i (path D i m)) {z : Fin M.diagram.B}
    (onArc : z∈steps D i m) (tag : face D z∈layer D (Q D) 0) :
    ∀u∉steps D i m, face D u∈layer D (Q D) 1:=by
  intro u outside
  apply B18.Caps.Quad.B18Actual.QuadOuter.mixed_edge D
  intro pure
  obtain ⟨e,one⟩:=Finset.card_eq_one.mp ear
  have h:=(pure_iff D (face D u)).mp pure
  rw [one,Finset.mem_singleton] at h tag
  have same:face D u=face D z:=h.trans tag.symm
  have inside:face D u∈Classification.ThreeEdge.capFaces D W:=same.symm ▸ (Classification.ThreeEdge.boundary_face_side D W hm z).mpr onArc
  exact outside ((Classification.ThreeEdge.boundary_face_side D W hm u).mp inside)

theorem marked_port (mix : MixedSpan D) (a : Fin 11) (q : Bool) (u : Fin 4)
    (included : u.val≤Model.ZeroCutWords.width q) (z : Port M P whole)
    (shell : z.1=shellAt M P (a.val+11+u.val)) (jumped : jump M P whole z.1 z.2=2) :
    ∃e∈steps D (beginOwner M P whole a) (total (step M P hk whole) a q),
      face D e∈layer D (Q D) 0:=by
  rcases z with ⟨sh,j⟩
  dsimp only at shell jumped
  subst sh
  let t:=a.val+11
  let sh:=shellAt M P (t+u.val)
  change jump M P whole sh j=2 at jumped
  let walk:=B18.Planar.B18Actual.RunGeometry.walked M P whole
  let delta:=B18.Planar.B18Actual.RunGeometry.offset M P whole sh j.val
  let m:=total (step M P hk whole) a q
  let i:=beginOwner M P whole a
  let e:=B18.K10.B18Actual.TenCollar.ownerAt M P (walk (t+u.val)+delta)
  have nondec : Monotone walk:=fun _ _ h=>Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono h) (fun _ _ _=>Nat.zero_le _)
  have nondecOff : Monotone (B18.Planar.B18Actual.RunGeometry.offset M P whole sh):=fun _ _ h=>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _=>Nat.zero_le _)
  have next:=B18.Planar.B18Actual.RunGeometry.next_offset M P whole sh j
  have reach:=nondecOff (show j.val+1≤B15.PositiveCells.ShellFan.width M P whole sh from j.isLt)
  change _≤B18.Planar.B18Actual.RunGeometry.steps M P whole sh at reach
  have localEnd : walk (t+u.val+1)=walk (t+u.val)+B18.Planar.B18Actual.RunGeometry.steps M P whole sh:=by
    simp only [walk,B18.Planar.B18Actual.RunGeometry.walked,Finset.sum_range_succ,sh]
  have start:=nondec (show t≤t+u.val by omega)
  have stop:=nondec (show t+u.val+1≤t+Model.ZeroCutWords.width q+1 by omega)
  have finish : walk (t+Model.ZeroCutWords.width q+1)=walk t+m:=walk_span M P hk whole a q
  have inside : walk (t+u.val)+delta-walk t<m:=by dsimp only [delta];omega
  have id : path D i (walk (t+u.val)+delta-walk t)=e:=by
    change path D (path D (B18.Planar.B18Actual.RunGeometry.origin M P) (walk t)) _=path D _ _
    rw [path_add M]
    congr 1
    omega
  refine ⟨e,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr inside,id⟩
  · rcases B18.K10.B18Actual.TenCollar.face_at M P whole mix (t+u.val) j with ⟨one,_⟩|⟨_,tag,_⟩
    · change jump M P whole sh j=1 at one;omega
    · exact (pure_iff D (face D e)).mp tag.pure

/-- A shell beyond the measured cap gives two consecutive original outer edges
in its complementary arc.  They carry the very same pure OOO, with its genuine
mixed chord face supplied by the original receiving port. -/
theorem outside_port (mix : MixedSpan D) (a : Fin 11) (q : Bool) (u : Fin 11)
    (beyond : Model.ZeroCutWords.width q<u.val) (z : Port M P whole)
    (shell : z.1=shellAt M P (a.val+11+u.val)) (jumped : jump M P whole z.1 z.2=2) :
    let arc:=steps D (beginOwner M P whole a) (total (step M P hk whole) a q)
    ∃e : Fin M.diagram.B,e∉arc ∧ N D e∉arc ∧ Cuts.CutPrices.starts D e:=by
  rcases z with ⟨sh,j⟩
  dsimp only at shell jumped
  subst sh
  let t:=a.val+11
  let sh:=shellAt M P (t+u.val)
  change jump M P whole sh j=2 at jumped
  let walk:=B18.Planar.B18Actual.RunGeometry.walked M P whole
  let delta:=B18.Planar.B18Actual.RunGeometry.offset M P whole sh j.val
  let m:=total (step M P hk whole) a q
  let i:=beginOwner M P whole a
  let e:=B18.K10.B18Actual.TenCollar.ownerAt M P (walk (t+u.val)+delta)
  let g:=walk (t+u.val)+delta-walk t
  have first:=B18.Caps.Quad.B18Actual.QuadBlocks.increasing M P whole (i:=t) (j:=t+u.val) (by omega)
  have after:=B18.Caps.Quad.B18Actual.QuadBlocks.increasing M P whole (i:=t+Model.ZeroCutWords.width q+1) (j:=t+u.val) (by omega)
  have last:=B18.Caps.Quad.B18Actual.QuadBlocks.increasing M P whole (i:=t+u.val+1) (j:=t+11) (by have:=u.isLt;omega)
  have stop : walk (t+Model.ZeroCutWords.width q+1)=walk t+m:=walk_span M P hk whole a q
  have lap : walk (t+11)=M.diagram.B+walk t:=by
    rw [show t+11=P.size+t by omega]
    exact B18.Caps.Quad.B18Actual.QuadBlocks.period M P whole mix t
  have localEnd : walk (t+u.val+1)=walk (t+u.val)+B18.Planar.B18Actual.RunGeometry.steps M P whole sh:=
    B18.Caps.Quad.B18Actual.QuadBlocks.next M P whole (t+u.val)
  have next:=B18.Planar.B18Actual.RunGeometry.next_offset M P whole sh j
  have offmono : Monotone (B18.Planar.B18Actual.RunGeometry.offset M P whole sh):=fun _ _ h=>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _=>Nat.zero_le _)
  have reach:=offmono (show j.val+1≤B15.PositiveCells.ShellFan.width M P whole sh from j.isLt)
  change _≤B18.Planar.B18Actual.RunGeometry.steps M P whole sh at reach
  change B18.Planar.B18Actual.RunGeometry.offset M P whole sh (j.val+1)=delta+jump M P whole sh j at next
  change walk t≤walk (t+u.val) at first
  change walk (t+Model.ZeroCutWords.width q+1)≤walk (t+u.val) at after
  change walk (t+u.val+1)≤walk (t+11) at last
  have ge : m≤g:=by dsimp only [g];omega
  have lt : g+1<M.diagram.B:=by dsimp only [g];omega
  have id : path D i g=e:=by
    change path D (path D (B18.Planar.B18Actual.RunGeometry.origin M P) (walk t)) g=path D _ _
    rw [path_add M]
    congr 1
    dsimp only [g]
    omega
  have second : path D i (g+1)=N D e:=by
    change path D i (g+1)=M.diagram.boundary.next e
    rw [path_step,id]
  have absent (n : Nat) (low : m≤n) (high : n<M.diagram.B) : path D i n∉steps D i m:=by
    rintro old
    obtain ⟨k,mem,eq⟩:=Finset.mem_image.mp old
    have small:=Finset.mem_range.mp mem
    have same:=path_injOn D i (k:=M.diagram.B) le_rfl (Finset.mem_range.mpr (by omega : k<M.diagram.B))
      (Finset.mem_range.mpr high) eq
    omega
  refine ⟨e,id ▸ absent g ge (by omega),second ▸ absent (g+1) (by omega) lt,?_⟩
  rcases B18.K10.B18Actual.TenCollar.face_at M P whole mix (t+u.val) j with ⟨one,_⟩|⟨_,tag,_⟩
  · change jump M P whole sh j=1 at one;omega
  · exact ⟨⟨_,(atom_incidence M P whole sh j).2.1⟩,tag⟩

/-- Since the outside ear is the only pure boundary face, every edge of the
measured arc has a real ordinary SOO. Both implications use the same cut. -/
theorem inside_ordinary (ear : ears D=1) {i : Fin M.diagram.B} {m : Nat} (bound : m≤M.diagram.B)
    (W : Classification.ThreeEdge.Cut D i (path D i m)) {z : Fin M.diagram.B} (outside : z∉steps D i m)
    (start : Cuts.CutPrices.starts D z) : ∀u∈steps D i m,face D u∈layer D (Q D) 1:=by
  obtain ⟨f,tag⟩:=start
  have tagged:face D z∈layer D (Q D) 0:=(pure_iff D _).mp tag.pure
  intro u inside
  apply B18.Caps.Quad.B18Actual.QuadOuter.mixed_edge D
  intro pure
  have h:=(pure_iff D (face D u)).mp pure
  obtain ⟨e,one⟩:=Finset.card_eq_one.mp ear
  rw [one,Finset.mem_singleton] at h tagged
  have same:face D u=face D z:=h.trans tagged.symm
  have real:= (Classification.ThreeEdge.boundary_face_side D W bound u).mpr inside
  exact outside ((Classification.ThreeEdge.boundary_face_side D W bound z).mp (same ▸ real))

/-- All other original boundary incidences, including the other exterior ones,
carry ordinary SOO faces.  The outside pure face occurs at exactly its two edges. -/
theorem ordinary_off_pair (ear : ears D=1) {e : Fin M.diagram.B} (start : Cuts.CutPrices.starts D e)
    (j : Fin M.diagram.B) (away : j≠e) (next : j≠N D e) : face D j∈layer D (Q D) 1:=by
  let T:=Cuts.CutPrices.tag D e start
  apply B18.Caps.Quad.B18Actual.QuadOuter.mixed_edge D
  intro pure
  have h:=(pure_iff D (face D j)).mp pure
  have tagged:face D T.i∈layer D (Q D) 0:=(pure_iff D _).mp T.link.pure
  obtain ⟨one,eq⟩:=Finset.card_eq_one.mp ear
  rw [eq,Finset.mem_singleton] at h tagged
  exact (Cuts.CutOwners.tag_indices D T j (h.trans tagged.symm)).elim away next

private theorem shell_order_out : ∀(b j s : Fin 11) (d q : Bool),let p:Motion 11:=⟨b,d⟩
    j∉sites s q → ∃u : Fin 11,Model.ZeroCutWords.width q<u.val ∧
      p.site j=((first p s q).val+11+u.val:Nat):=by native_decide

/-- Recover the ordered pair of original complementary edges directly from the
synchronized chart mark. This includes reindexing by a reflected shell cycle. -/
theorem outside_pair (mix : MixedSpan D) (p : Motion 11) {w : Code 11}
    (H : Synchronized M P hk p whole w) (s : Fin 11) (q : Bool)
    (j : Fin 11) (b : Fin 3) (mark : w.ear=some (j,b)) (away : j∉sites s q) :
    let a:=first p s q
    let arc:=steps D (beginOwner M P whole a) (total (step M P hk whole) a q)
    ∃e : Fin M.diagram.B,e∉arc ∧ N D e∉arc ∧ Cuts.CutPrices.starts D e:=by
  let a:=first p s q
  obtain ⟨_,port,one,shell,_⟩:=H.location j b mark
  have existsPort:port∈B18.Planar.B18Actual.RunGeometry.marked M P whole:=by rw [one];simp
  have paid:jump M P whole port.1 port.2=2:=(Finset.mem_filter.mp existsPort).2
  obtain ⟨u,apart,idx⟩:=shell_order_out p.start j s p.back q away
  have atShell:port.1=shellAt M P (a.val+11+u.val):=by
    rw [shell,shellNumber M P hk]
    change (p.site j).cast hk.symm=((a.val+11+u.val:Nat):Fin 11).cast hk.symm
    exact congrArg (Fin.cast hk.symm) idx
  exact outside_port M P hk whole mix a q u apart port atShell paid

private theorem shell_order : ∀(b j s : Fin 11) (d q : Bool),let p:Motion 11:=⟨b,d⟩
    j∈sites s q → ∃u : Fin 4,u.val≤Model.ZeroCutWords.width q ∧
      p.site j=((first p s q).val+11+u.val:Nat):=by native_decide

/-- Six to eight traversed owners, with the sole true ear on the measured
forward arc. The two neighboring SSO faces are recovered from the receiving run. -/
theorem inner (hm : M.diagram.m=30) (hb : M.diagram.B=17) (ear : ears D=1) (a : Fin 11) (q : Bool)
    (edge : VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.vertex M P hk a 0)
      (B18.K10.B18Actual.TenCuts.vertex M P hk a (Model.ZeroCutWords.width q:Fin 11)))
    (lo : 6≤total (step M P hk whole) a q) (hi : total (step M P hk whole) a q≤8)
    (z : Fin M.diagram.B) (onArc : z∈steps D (beginOwner M P whole a) (total (step M P hk whole) a q))
    (tag : face D z∈layer D (Q D) 0) : False:=by
  let i:=beginOwner M P whole a
  let m:=total (step M P hk whole) a q
  have span:=mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have width:(Model.ZeroCutWords.width q:Fin 11)=2 ∨ (Model.ZeroCutWords.width q:Fin 11)=3:=by cases q <;> decide
  obtain ⟨f,j,left,right⟩:=adjacent_faces M P hk whole span a q
  exact DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces.actual_local M P whole (Or.inr rfl) hk hm hb a _ width i m lo hi edge f j left right
    (fun W=>ordinary M ear (by omega) W onArc tag)

/-- The unique marked receiving shell occurs in the chart arc. The original marked
port, the true pure OOO face and its boundary index are obtained from synchronization. -/
theorem positioned (hm : M.diagram.m=30) (hb : M.diagram.B=17) (ear : ears D=1)
    {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} (p : Motion 11) {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) {w : Code 11}
    (H : Synchronized M P hk p whole w) (s : Fin 11) (q : Bool)
    (lo : 6≤total (advance w) s q) (hi : total (advance w) s q≤8)
    (f : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cell) (fm:f∈fs) (start:s.val∈f) (finish:(s+(Model.ZeroCutWords.width q:Fin 11)).val∈f)
    (j : Fin 11) (b : Fin 3) (mark:w.ear=some (j,b)) (localEar:j∈sites s q) : False:=by
  let a:=first p s q
  obtain ⟨_,port,one,shell,_⟩:=H.location j b mark
  have existsPort:port∈B18.Planar.B18Actual.RunGeometry.marked M P whole:=by rw [one];simp
  have paid:jump M P whole port.1 port.2=2:=(Finset.mem_filter.mp existsPort).2
  obtain ⟨u,fit,idx⟩:=shell_order p.start j s p.back q localEar
  have atShell:port.1=shellAt M P (a.val+11+u.val):=by
    rw [shell,shellNumber M P hk]
    change (p.site j).cast hk.symm=((a.val+11+u.val:Nat):Fin 11).cast hk.symm
    exact congrArg (Fin.cast hk.symm) idx
  have span:=mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨z,inc,tag⟩:=marked_port M P hk whole span a q u fit port atShell paid
  have eq:=rotate p s q (step M P hk whole) (advance w) H.steps
  have edge:=chord_at M P hk p N s q f fm start finish
  exact inner M P hk whole hm hb ear a q (by simpa only [B18.K10.B18Actual.TenCuts.vertex,add_zero] using edge)
    (eq ▸ lo) (eq ▸ hi) z inc tag

def tooWide (w : Code 11) (s : Fin 11) (q : Bool) :=
  let m:=total (advance w) s q
  decide (9≤m) || match w.ear with
    | none => false
    | some (j,_) => decide (6≤m ∧ m≤8 ∧ j∈sites s q)

def rejected (fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells) : Code 11→Bool :=
  let cuts:=chords fs
  fun w=>cuts.any fun (s,q)=>tooWide w s q

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=17) (ear : ears D=1)
    {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} (p : Motion 11) {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) {w : Code 11}
    (H : Synchronized M P hk p whole w) : rejected fs w=false:=by
  cases found:rejected fs w with
  | false=>rfl
  | true=>
    obtain ⟨⟨s,q⟩,slot,yes⟩:=List.any_eq_true.mp found
    obtain ⟨f,mem,start,finish⟩:=chord_mem slot
    rcases Bool.or_eq_true_iff.mp yes with long|short
    · exact False.elim (nine_at M P hk whole hm hb p N H s q (of_decide_eq_true long) f mem start finish)
    · cases flag:w.ear with
      | none=>simp [flag] at short
      | some pair=>
        rcases pair with ⟨j,b⟩
        simp only [flag] at short
        obtain ⟨lo,hi,here⟩:=of_decide_eq_true short
        exact False.elim (positioned M P hk whole hm hb ear p N H s q lo hi f mem start finish j b flag here)

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroMarkedCut
