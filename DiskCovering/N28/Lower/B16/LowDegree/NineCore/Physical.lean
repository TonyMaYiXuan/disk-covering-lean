module

public import DiskCovering.N28.Lower.B16.LowDegree.NineCore.Inventory

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.NineCore
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.B16.LowDegree.LocalPort DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak
open scoped Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading 9 A.rim.size rev) (D : Labels A)

def center (i : Node) := if h : i.val<9 then label A S ⟨i.val,h⟩ else D.deep ⟨i.val-9,by omega⟩
def original := Graph.mk (Labels.ears S) D.deepEdges (List.ofFn (D.slots S))

theorem edge (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (i j : Node) :
    (original S D).adj i j=true ↔ VoronoiAdjacent d (center S D i) (center S D j) := by
  have read (i : Shell) : masks (List.ofFn (D.slots S)) i=D.slots S i := by
    have hi : i.val < (List.ofFn (D.slots S)).length := by
      simpa only [List.length_ofFn] using i.isLt
    rw [masks, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, List.getElem_ofFn]
  by_cases a : i.val < 9 <;> by_cases b : j.val < 9
  · simpa only [original, Graph.adj, center, dite_eq_left a, dite_eq_left b]
      using Labels.shell_iff S h9 hu hn (⟨i.val, a⟩ : Shell) ⟨j.val, b⟩
  · simp only [original, Graph.adj, center, dite_eq_left a, dite_eq_right b, read, Labels.M]
  · simp only [original, Graph.adj, center, dite_eq_right a, dite_eq_left b, read, Labels.M]
    exact Labels.symm _ _
  · simp only [original, Graph.adj, center, dite_eq_right a, dite_eq_right b, Labels.Dd]

theorem exclude_entry (h9 : A.rim.size=9) (h16 : C.count=16) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d x).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d x).card=5)
    (sw : DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots (DiskCovering.N28.Lower.Classification.AnnularReading.word A S)=true)
    (t : Entry) (eq : t.graph=original S D) (ok : t.valid (DiskCovering.N28.Lower.Classification.AnnularReading.word A S)=true) : False := by
  obtain ⟨b,gb,rb⟩:=(Option.any_eq_true _ _).mp ok
  obtain ⟨r,gr,chk⟩:=(Option.any_eq_true _ _).mp rb
  have hr:=List.mem_of_getElem? gr
  obtain ⟨O,H⟩:=DiskCovering.N28.Lower.Classification.AnnularReading.actual_faces A S h16 (by decide) Q ho
  let tail (v : Site):=reflected rev (d (center S D (t.node v)))
  let w:=DiskCovering.N28.Lower.Classification.AnnularReading.word A S
  let T:=DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.layoutWith S O H h16 (by decide) tail
  have len : w.length=9 := DiskCovering.N28.Lower.Classification.AnnularReading.word_length A S
  have realize (v : Site) (hv : inside v) : T.point v=reflected rev (d (center S D (t.node v))) := by
    obtain ⟨lo,hi⟩:=hv
    by_cases small : v.val<41
    · let i : Shell:=⟨v.val-32,by omega⟩
      let j : Fin w.length:=Fin.cast len.symm i
      have vh : siteAt (32+i.val)=v := by
        apply Fin.ext
        change (32+(v.val-32))%86=v.val
        rw [Nat.add_sub_of_le lo,Nat.mod_eq_of_lt v.isLt]
      have node : (t.node v).val=i.val := by simp only [Entry.node,small,ite_true,Fin.val_ofNat,
        Nat.mod_eq_of_lt (show v.val-32<12 by omega),i]
      have read:=T.shellSite j
      change T.point (siteAt (32+i.val))=reflected rev (d (A.rim.vertex ((UnmarkedRing.Reading.castSource len S).map j))) at read
      rw [cast_map] at read
      rw [vh] at read
      have hlt : (t.node v).val < 9 := by rw [node]; exact i.isLt
      rw [read, center, dite_eq_left hlt]
      have castBack : Fin.cast len j = i := Fin.ext rfl
      have index : i = (⟨(t.node v).val, hlt⟩ : Shell) := Fin.ext node.symm
      rw [castBack, index]
      rfl
    · change (if a : v.val<16 then _ else if b : v.val<32 then _ else if c : v.val<32+w.length then _ else tail v)=_
      rw [dite_eq_right (show ¬v.val < 16 by omega),
        dite_eq_right (show ¬v.val < 32 by omega)]
      have outside : ¬ v.val < 32 + w.length := by rw [len]; exact small
      rw [dite_eq_right outside]
  apply DiskCovering.N28.Lower.Energy.Area.Network.excludes r (b.2.checked_rows r hr) T.point
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp chk).2 q hq) with hq|hq
  · exact DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.physical_points_with S O H tail h16 (by decide) ho hn hu.le hx hd sw q hq
  · cases q with
    | face a b c pa pb pc h =>
      obtain ⟨ha,hb,hc,ab,bc,ca⟩:=of_decide_eq_true hq
      rw [eq] at ab bc ca
      have adm:=edge S D h9 hu hn
      obtain ⟨f,hf⟩:=Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
        ((adm _ _).mp ab) ((adm _ _).mp bc) ((adm _ _).mp ca)
      change ∃ u : Point,sqDist u (T.point a)=sqDist u (T.point b) ∧
        sqDist u (T.point a)=sqDist u (T.point c) ∧ sqDist u (T.point a)≤_
      rw [realize a ha,realize b hb,realize c hc]
      exact witness hn f hf rev
    | _ => simp only [Entry.extra, Bool.false_eq_true] at hq

/-- The whole ordinary nine-shell, three-deep low-degree branch. This begins
with the actual central block, boundary owners, and original Voronoi degrees. -/
theorem excludes (A : Frame d σ C) (h16 : C.count=16) (h9 : A.rim.size=9)
    (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) (hw : ∀ i,A.advance i≤3)
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (hp : PrivateWitnesses d σ)
    {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d x).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d x).card=5) : False := by
  obtain ⟨rev,S,hw,ports⟩:=DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.original A h16 h9 (Or.inl rfl) Q ho hw hn hu hp hx hd
  obtain ⟨B,hB,bw⟩:=Inventory.bank hw
  obtain ⟨sw,free,rows,covered⟩:=Bank.good (Inventory.all_checked B hB)
  let D:=labels A (three A h16 h9 Q)
  have valid:=source S D h9 hu hn hp Q hx hd B.spec bw free (fun p hh => ports p (bw ▸ Inventory.paid hB hh))
  obtain ⟨t,ht,matchGraph⟩:=covered _ valid
  exact exclude_entry S D h9 h16 hu hn hp Q ho hx hd (bw ▸ sw) t matchGraph (bw ▸ rows t ht)

end
end DiskCovering.N28.Lower.B16.LowDegree.NineCore
