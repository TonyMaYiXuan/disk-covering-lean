module

public import DiskCovering.N29.Lower.B18.PortData
public import DiskCovering.N29.Lower.B18.PortSimplex
meta import DiskCovering.N29.Lower.B18.PortData
meta import DiskCovering.N29.Lower.B18.PortSimplex

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos)
open Geometry.Basic (length length_sq length_vsub_triangle unitDisk_iff vsmul)
open Geometry.Radial (sqDist_vsmul)
open Energy.Graph (edgeNetwork weightedEnergy)
open DiskCovering.Energy Energy.Graph
open scoped BigOperators
abbrev Node := Fin 40
def center (i : Fin 11) : Node := ⟨i.val,by omega⟩
def inner (i : Fin 11) : Node := ⟨11+i.val,by omega⟩
def outer (i : Fin 9) : Node := ⟨22+i.val,by omega⟩
def tip (i : Fin 9) : Node := ⟨31+i.val,by omega⟩
def shell (i : Fin 9) : Fin 11 := ⟨i.val,by omega⟩

/-- Ordered 9 perimeter DSS faces plus the two DDS faces. -/
def labelFor (fan : Fin 9) (i : Fin 11) (k : Fin 3) : Fin 11 :=
  if h : i.val<9 then
    let v : Fin 9 := ⟨i.val,h⟩
    if k=0 then shell v else if k=1 then shell (finRotate 9 v) else if i.val<fan.val then 9 else 10
  else if k=0 then 9 else if k=1 then 10 else if i.val=9 then 0 else shell fan

abbrev labelAt := labelFor 2

def physicalEdge (e : Fin 60) := edgeData.get e
def normalizedWeight (e : Fin 60) : ℚ := (rodWeight.get e : ℚ)/weightSum
def portEdge (p : Fin 36) : Node × Node := (tip (portData.get p).1,tip (portData.get p).2)

def edgesFor (labels : Fin 11→Fin 3→Fin 11) (e : Fin 60) : Node×Node :=
  if h : e.val<33 then
    let f : Fin 11 := ⟨e.val/3,by omega⟩
    let s : Fin 3 := ⟨e.val%3,Nat.mod_lt _ (by decide)⟩
    (center (labels f s),inner f)
  else if h' : e.val<51 then
    let i : Fin 9 := ⟨(e.val-33)/2,by omega⟩
    (center (shell (if (e.val-33)%2=0 then i else finRotate 9 i)),outer i)
  else
    let i : Fin 9 := ⟨e.val-51,by omega⟩
    (outer i,tip i)

abbrev byLabel := edgesFor labelAt

theorem rods_original : ∀ e, physicalEdge e=byLabel e := by native_decide

def graph {E : Type*} [Fintype E] (es : E→Node×Node) (w : E→ℚ)
    (i j : Node) : ℚ := ∑ e, if (es e).1≠(es e).2 then
      (if (es e).1=i ∧ (es e).2=j then w e else 0) +
      (if (es e).1=j ∧ (es e).2=i then w e else 0) else 0

theorem graph_cast {E : Type*} [Fintype E] (es : E→Node×Node) (w : E→ℚ) :
    (fun i j => (graph es w i j:ℝ))=edgeNetwork es (fun e => (w e:ℝ)) := by
  funext i j
  unfold graph edgeNetwork
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (es e).1 ≠ (es e).2
  · rw [ite_eq_left h, ite_eq_left h, Rat.cast_add]
    split_ifs <;> simp only [Rat.cast_zero]
  · simp only [ite_eq_right h, Rat.cast_zero]

/-- All 1,600 rational Laplacian entries, including the 31 positive
interior pivots and the exact response on 36 original unordered pairs. -/
theorem positive_gram : Energy.Graph.BoundaryGramResponse.check (graph physicalEdge normalizedWeight)
    (graph portEdge conductance.get) gram=true := by native_decide

theorem response_le_rods (z : Node→Point) :
    weightedEnergy portEdge (fun p => (conductance.get p:ℝ)) z ≤
      weightedEnergy physicalEdge (fun e => (normalizedWeight e:ℝ)) z := by
  have h := Energy.Graph.BoundaryGramResponse.check_sound _ _ _ positive_gram z
  simpa only [graph_cast,networkEnergy_edgeNetwork] using h

noncomputable section
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
def placement (s f : Fin 11→Point) (w : Fin 9→Point) (j : Node) : Point :=
  if h : j.val<11 then vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (s ⟨j.val,h⟩)
  else if h : j.val<22 then vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (f ⟨j.val-11,by omega⟩)
  else if h : j.val<31 then vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w ⟨j.val-22,by omega⟩)
  else DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w ⟨j.val-31,by omega⟩)

@[simp] theorem at_center (s f : Fin 11→Point) (w : Fin 9→Point) (j : Fin 11) :
    placement s f w (center j)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (s j) := by simp [placement,center,j.isLt]
@[simp] theorem at_inner (s f : Fin 11→Point) (w : Fin 9→Point) (j : Fin 11) :
    placement s f w (inner j)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (f j) := by
  simp [placement,inner,show 11+j.val<22 by omega]
@[simp] theorem at_outer (s f : Fin 11→Point) (w : Fin 9→Point) (j : Fin 9) :
    placement s f w (outer j)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w j) := by
  simp [placement,outer,show 22+j.val<31 by omega,show ¬22+j.val<11 by omega]
@[simp] theorem at_tip (s f : Fin 11→Point) (w : Fin 9→Point) (j : Fin 9) :
    placement s f w (tip j)=DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w j) := by
  simp [placement,tip,show ¬31+j.val<11 by omega,show ¬31+j.val<22 by omega]

def rodCap {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n) (e : Fin 60) :=
  if h : e.val<51 then (1:ℝ) else
    (1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.radial (d (o ⟨e.val-51,by omega⟩)))^2

def response (w : Fin 9→Point) :=
  ∑ p : Fin 36,(conductance.get p:ℝ)*sqDist (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (portData.get p).1)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (portData.get p).2))

/-- The two/fan-seven representative uses only the actual eleven inside
faces, the existing original exterior face witnesses and their radial
anchors. The nine auxiliary rods have their real owner-specific budgets. -/
theorem physical_realization {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (labels : Fin 11→Fin 3→Fin 11)
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (v : Fin 11→Fin n) (o : Fin 9→Fin n)
    (faces : ∀ i, Finset.univ.image (fun k => v (labels i k))∈D.labels.1)
    (ports : DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.PhysicalPorts d r (fun i => v (shell i)) o) :
    ∃ (w : Fin 9→Point) (z : Node→Point),(∑ i,DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.turn w i)=2*Real.pi ∧
      (∀ i,0<length (w i)) ∧ (∀ i,|DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.turn w i|≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.capAt o i:ℝ)) ∧
      (∀ i,z (tip i)=DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w i)) ∧
      (∀ e : Fin 60,sqDist (z (edgesFor labels e).1) (z (edgesFor labels e).2)≤rodCap d o e) ∧
      (∀ i,z (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i)) ∧
      (∀ i,radial (d (o i))-1≤radial (w i) ∧ radial (w i)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) ∧
      ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i)))) := by
  obtain ⟨w,wind,h⟩ := ports
  have fields (i) := h i
  have make (i : Fin 11) : ∃ p : Point, ∀ k,sqDist (d (v (labels i k))) p≤r^2 := by
    obtain ⟨p,_,hp⟩ := D.face_rods L.covering (faces i)
    exact ⟨p,fun k => (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).1⟩
  choose f hf using make
  let z := placement (fun i => d (v i)) f w
  have hr := cover_radius_pos L.covering
  have qr : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := ((lt_div_iff₀ hr).mp (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.scaled_target hr hu)).le
  have scale {a b : Point} (h : sqDist a b≤r^2) : sqDist (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) a) (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) b)≤1 := by
    rw [sqDist_vsmul]
    calc _ ≤ (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*r^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
         _ = ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r)^2 := by ring
         _ ≤ 1 := by nlinarith [sq_nonneg (1-(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r),
           mul_nonneg (sub_nonneg.mpr qr) (show 0≤1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r by
             have qpos : 0≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]
             positivity)]
  have legs (e : Fin 60) : sqDist (z (edgesFor labels e).1) (z (edgesFor labels e).2)≤rodCap d o e := by
    by_cases hi : e.val<33
    · simp only [edgesFor,hi,↓reduceDIte,z,at_center,at_inner,rodCap,show e.val<51 by omega]
      exact scale (hf _ _)
    · by_cases ho : e.val<51
      · let i : Fin 9 := ⟨(e.val-33)/2,by omega⟩
        obtain ⟨_,left,right,_⟩ := fields i
        by_cases side : (e.val-33)%2=0
        · simpa [edgesFor,hi,ho,side,z,rodCap,i] using scale left
        · simpa [edgesFor,hi,ho,side,z,rodCap,i] using scale right
      · let i : Fin 9 := ⟨e.val-51,by omega⟩
        obtain ⟨_,_,_,_,_,_,_,leg,_⟩ := fields i
        simpa [edgesFor,hi,ho,z,rodCap,i] using leg
  refine ⟨w,z,wind,fun i => (fields i).2.2.2.2.1,fun i => (fields i).2.2.2.2.2.2.2.2.2,
    fun i => at_tip _ _ _ i,legs,fun i => at_outer _ _ _ i,?_,fun i => (fields i).2.2.2.2.2.2.2.2.1⟩
  intro i
  obtain ⟨inside,_,_,owner,_,_,_,_,_,_⟩ := fields i
  have tri := length_vsub_triangle (d (o i)) (w i) (0,0)
  simp only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at tri
  have bound := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr.le owner
  have qp : 0≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]
  have hi : length (w i)≤1 := by nlinarith [(unitDisk_iff _).mp inside,length_sq (w i)]
  refine ⟨?_,by simpa [radial] using mul_le_mul_of_nonneg_left hi qp⟩
  dsimp only [radial]
  nlinarith only [mul_le_mul_of_nonneg_left (show length (d (o i))≤r+length (w i) by linarith only [tri,bound]) qp,qr]

theorem physical_bound {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (labels : Fin 11→Fin 3→Fin 11) (es : Fin 60→Node×Node) (weight : Fin 60→ℚ)
    (pairs : Fin 36→Fin 9×Fin 9) (cond : Fin 36→ℚ) (positive : ∀ e,0≤weight e)
    (layout : ∀ e,es e=edgesFor labels e)
    (domination : ∀ z : Node→Point,weightedEnergy (fun p => (tip (pairs p).1,tip (pairs p).2))
      (fun p => (cond p:ℝ)) z ≤ weightedEnergy es (fun e => (weight e:ℝ)) z)
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (v : Fin 11→Fin n) (o : Fin 9→Fin n)
    (faces : ∀ i, Finset.univ.image (fun k => v (labels i k))∈D.labels.1)
    (ports : DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.PhysicalPorts d r (fun i => v (shell i)) o) :
    ∃ w : Fin 9→Point,(∑ i,DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.turn w i)=2*Real.pi ∧ (∀ i,0<length (w i)) ∧
      (∀ i,|DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.turn w i|≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.capAt o i:ℝ)) ∧
      (∑ p : Fin 36,(cond p:ℝ)*sqDist (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (pairs p).1)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (pairs p).2))) ≤ ∑ e : Fin 60, (weight e:ℝ)*rodCap d o e := by
  obtain ⟨w,z,wind,far,caps,tips,actual,_,_,_⟩ := physical_realization labels D L hu v o faces ports
  have legs (e : Fin 60) : sqDist (z (es e).1) (z (es e).2)≤rodCap d o e := by rw [layout]; exact actual e
  refine ⟨w,wind,far,caps,?_⟩
  calc
    _ = weightedEnergy (fun p => (tip (pairs p).1,tip (pairs p).2)) (fun p => (cond p:ℝ)) z := by
      simp [weightedEnergy,tips]
    _ ≤ weightedEnergy es (fun e => (weight e:ℝ)) z := domination z
    _ ≤ _ := Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (legs e) (by exact (Rat.cast_nonneg (K := ℝ)).mpr (positive e)))

theorem physical_response {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (v : Fin 11→Fin n) (o : Fin 9→Fin n)
    (faces : ∀ i, Finset.univ.image (fun k => v (labelAt i k))∈D.labels.1)
    (ports : DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.PhysicalPorts d r (fun i => v (shell i)) o) :
    ∃ w : Fin 9→Point,(∑ i,DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.turn w i)=2*Real.pi ∧ (∀ i,0<length (w i)) ∧
      (∀ i,|DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.turn w i|≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.capAt o i:ℝ)) ∧
      response w ≤ ∑ e : Fin 60, (normalizedWeight e:ℝ)*rodCap d o e :=
  physical_bound labelAt physicalEdge normalizedWeight portData.get conductance.get
    (fun e => by unfold normalizedWeight; positivity) rods_original response_le_rods D L hu v o faces ports
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
