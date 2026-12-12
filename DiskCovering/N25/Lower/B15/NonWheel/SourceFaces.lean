module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceWindows
public import DiskCovering.N25.Lower.B15.K9.Exterior.Pocket

@[expose] public section

/-! Image a triple of original centers back into the actual central face set.
The only use of a three-cycle is in the normalized original covering. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.SourceFaces
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Exterior.NineExterior DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open scoped Classical
noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : K9.Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : CyclicMap 9) (rev : Bool)

def moved (m : CyclicMap 9) (f : Finset Nat) := f.image (K9.Core.NineCore.Frame.turn (liftFrame m))

theorem to_source {t : Core} (hmatches : Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev) t) {f : Finset Nat}
    (hf : f∈t.faces) : moved m f∈K9.Core.NineCore.Actual.actualFaces C D P := by
  let K := K9.Core.NineCore.Actual.coreParameters C P
  let T := K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev
  let r := K9.Exterior.NineExterior.CanonicalWord.orientation m rev
  let labels := K9.Exterior.NineExterior.Relabel.labels C D P hB _ (K9.Exterior.NineExterior.PhysicalWord.order (K9.Exterior.NineExterior.Relabel.supports C D P hB m) r) m
    (K9.Exterior.NineExterior.Relabel.matches_word C D P hB m r)
  obtain ⟨q,mem,rfl⟩ := Finset.mem_image.mp hf
  have bounds := K9.Core.NineCore.triangle_bounds (Finset.mem_filter.mp mem).1
  let a : Fin 10 := ⟨q.1,by omega⟩
  let b : Fin 10 := ⟨q.2.1,by omega⟩
  let c : Fin 10 := ⟨q.2.2,bounds.2.2⟩
  have eqn (v : Fin 10) : Fin.ofNat 10 v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have actual := (Finset.mem_filter.mp mem).2
  change t.edge (Fin.ofNat 10 a.val) (Fin.ofNat 10 b.val) ∧
    t.edge (Fin.ofNat 10 b.val) (Fin.ofNat 10 c.val) ∧
    t.edge (Fin.ofNat 10 c.val) (Fin.ofNat 10 a.val) at actual
  simp only [eqn] at actual
  let idx := K9.Exterior.NineExterior.Relabel.centerIndex m
  let s := moved m (K9.Core.NineCore.faceVertices q)
  have image : s={(idx a).val,(idx b).val,(idx c).val} := by
    simp only [s,moved,K9.Core.NineCore.faceVertices,Finset.image_insert,Finset.image_singleton]
    change {(K9.Core.NineCore.Frame.vertex (liftFrame m) a).val,(K9.Core.NineCore.Frame.vertex (liftFrame m) b).val,
      (K9.Core.NineCore.Frame.vertex (liftFrame m) c).val}=_
    rw [center_index,center_index,center_index]
  have sub : s⊆Finset.range 10 := by
    intro j hj; rw [image] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> exact Finset.mem_range.mpr (Fin.isLt _)
  have link (v : Fin 10) : T.site (inner v)=Classification.GeneralCentralCoreActual.label C D K (idx v) := labels.binding v
  let F := Classification.GeneralCentralCoreActual.transport C D K s
  have placed : F={T.site (inner a),T.site (inner b),T.site (inner c)} := by
    dsimp only [F]
    rw [image,Classification.GeneralCentralCoreActual.transport_triple,link,link,link]
  have source : F∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock := by
    apply Finset.mem_filter.mpr
    rw [placed]
    refine ⟨DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
      ((hmatches _ _).mp actual.1) ((hmatches _ _).mp actual.2.1) ((hmatches _ _).mp actual.2.2),?_⟩
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> rw [link] <;> exact Classification.GeneralCentralCoreActual.label_mem C D K _
  rw [←Classification.GeneralCentralCoreActual.actual_faces_transport C D K] at source
  obtain ⟨g,gf,sg⟩ := Finset.mem_image.mp source
  have same := Classification.GeneralCentralCoreActual.transport_injective C D K
    (Classification.GeneralCentralCoreActual.actual_face_subset C D K gf) sub sg
  rw [same] at gf
  exact gf

def labels : CoreLabels (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev) :=
  K9.Exterior.NineExterior.Relabel.labels C D P hB _
    (K9.Exterior.NineExterior.PhysicalWord.order (K9.Exterior.NineExterior.Relabel.supports C D P hB m) (K9.Exterior.NineExterior.CanonicalWord.orientation m rev)) m
    (K9.Exterior.NineExterior.Relabel.matches_word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m rev))

theorem components {t : Core} {f : Finset Nat} (member : f∈t.faces) : f⊆Finset.range 10 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp member
  have ⟨ab,bc,upper⟩ := K9.Core.NineCore.triangle_bounds (Finset.mem_filter.mp hv).1
  intro n hn
  simp only [K9.Core.NineCore.faceVertices,Finset.mem_insert,Finset.mem_singleton] at hn
  apply Finset.mem_range.mpr
  omega

theorem subset {t : Core} (hmatches : Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev) t) :
    t.faces⊆(labels C D P hB m rev).faces := by
  let K := labels C D P hB m rev
  let F := liftFrame m
  have idx (v : Fin 10) : (K.index v).val=K9.Core.NineCore.Frame.turn F v.val :=
    congrArg Fin.val (center_index m v).symm
  intro f hf
  have orig := to_source C D P hB m rev hmatches hf
  refine Finset.mem_image.mpr ⟨moved m f,orig,?_⟩
  ext n
  constructor
  · intro hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    have h := (Finset.mem_filter.mp hv).2
    rw [idx v] at h
    obtain ⟨z,hz,eqn⟩ := Finset.mem_image.mp h
    exact (K9.Core.NineCore.Frame.turn_injective F eqn) ▸ hz
  · intro hn
    let v : Fin 10 := ⟨n,Finset.mem_range.mp (components hf hn)⟩
    refine Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rw [idx]
    exact Finset.mem_image.mpr ⟨n,hn,rfl⟩

def orderPair (m : CyclicMap 9) (cap : Fin 9) (n : Nat) : Fin 9 :=
  K9.Exterior.NineExterior.Relabel.rim m (if m.reversed then K9.Exterior.NineExterior.Pocket.atStep cap n else cap)

theorem ordered (m : CyclicMap 9) (cap : Fin 9) (n i : Nat) (hi : i≤n) (_hn : n≤7) :
    K9.Exterior.NineExterior.Relabel.rim m (K9.Exterior.NineExterior.Pocket.atStep cap i)=K9.Exterior.NineExterior.Pocket.atStep (orderPair m cap n) (if m.reversed then n-i else i) := by
  have := cap.isLt; have := m.shift.isLt
  apply Fin.ext
  cases h : m.reversed <;>
    simp [orderPair,K9.Exterior.NineExterior.Relabel.rim,K9.Exterior.NineExterior.Pocket.atStep,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,h] <;> omega

theorem triangle_forward (m : CyclicMap 9) (cap : Fin 9) (n i j k : Nat) (lo : i≤j) (mid : j≤k)
    (endp : k≤n) (hn : n≤7) :
    moved m (K9.Exterior.NineExterior.Pocket.triangle cap i j k)=
      if m.reversed then K9.Exterior.NineExterior.Pocket.triangle (orderPair m cap n) (n-k) (n-j) (n-i)
      else K9.Exterior.NineExterior.Pocket.triangle (orderPair m cap n) i j k := by
  have turn (s : Fin 9) : K9.Core.NineCore.Frame.turn (liftFrame m) s.val=(K9.Exterior.NineExterior.Relabel.rim m s).val := by
    cases h : m.reversed <;> simp [K9.Core.NineCore.Frame.turn,liftFrame,K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,s.isLt,h]
  simp only [moved,K9.Exterior.NineExterior.Pocket.triangle,Finset.image_insert,Finset.image_singleton,turn,
    ordered m cap n i (by omega) hn,ordered m cap n j (by omega) hn,ordered m cap n k endp hn]
  cases h : m.reversed
  · simp
  · ext v
    simp [Finset.mem_insert,Finset.mem_singleton,or_comm,or_assoc]

theorem fold_transport {t : Core} (fit : Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev) t)
    (s : Fin 9) (n : Nat) (hn : n≤7) (height a b : Nat) (ab : a≤b) (bn : b≤n)
    (positive : K9.Exterior.NineExterior.Pocket.folds t.faces s a b height=true) :
    let base := orderPair m s n
    K9.Exterior.NineExterior.Pocket.folds (K9.Core.NineCore.Actual.actualFaces C D P) base
      (if m.reversed then n-b else a) (if m.reversed then n-a else b) height=true := by
  dsimp only
  induction height generalizing a b with
  | zero =>
    have h : b=a+1 := of_decide_eq_true positive
    apply decide_eq_true
    cases orientation : m.reversed <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega
  | succ H ih =>
    obtain unit|more := Bool.or_eq_true_iff.mp positive
    · apply Bool.or_eq_true_iff.mpr; left
      have h : b=a+1 := of_decide_eq_true unit
      apply decide_eq_true
      cases orientation : m.reversed <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega
    obtain ⟨j,hj,split⟩ := List.any_eq_true.mp more
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp split
    obtain ⟨mem,child⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨aj,face⟩ := of_decide_eq_true mem
    have jb := List.mem_range.mp hj
    have source := to_source C D P hB m rev fit face
    rw [triangle_forward m s n a j b aj.le jb.le bn hn] at source
    have one := ih a j aj.le (by omega) child
    have two := ih j b jb.le bn right
    apply Bool.or_eq_true_iff.mpr; right
    cases h : m.reversed <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at one two source ⊢
    · exact List.any_eq_true.mpr ⟨j,hj,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨aj,source⟩,one⟩,two⟩⟩
    · exact List.any_eq_true.mpr ⟨n-j,List.mem_range.mpr (by omega),Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨by omega,source⟩,two⟩,one⟩⟩

theorem short {t : Core} (fit : Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev) t) :
    K9.Exterior.NineExterior.Pocket.long t.faces=false := by
  cases h : K9.Exterior.NineExterior.Pocket.long t.faces
  · rfl
  obtain ⟨s,_,hit⟩ := List.any_eq_true.mp h
  obtain ⟨n,mem,fold⟩ := List.any_eq_true.mp hit
  have low := mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at low
  have used := fold_transport C D P hB m rev fit s n (by omega) 6 0 n (by omega) (by omega) fold
  have transfer : K9.Exterior.NineExterior.Pocket.folds (K9.Core.NineCore.Actual.actualFaces C D P) (orderPair m s n) 0 n 6=true := by
    cases hr : m.reversed <;> simpa [hr] using used
  have excluded : K9.Exterior.NineExterior.Pocket.long (K9.Core.NineCore.Actual.actualFaces C D P)=true :=
    List.any_eq_true.mpr ⟨orderPair m s n,List.mem_finRange _,List.any_eq_true.mpr ⟨n,mem,transfer⟩⟩
  rw [K9.Exterior.NineExterior.Pocket.short_pockets C D P] at excluded
  contradiction

end
end DiskCovering.N25.Lower.B15.NonWheel.SourceFaces
