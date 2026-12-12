module

public import DiskCovering.N29.Lower.B18.MixedOriginal
public import DiskCovering.N29.Lower.B18.EarPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos)
open Geometry.Basic (length vsmul)
open Geometry.Radial (sqDist_swap sqDist_vsmul)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

structure Mask where
  B : Finset (Fin 9)
  sep : ∀ i∈B,slot i 1∉B

def doubleHead (M : Mask) : Fin M.B.card→Fin 9 := M.B.orderEmbOfFin rfl
def extra (M : Mask) (j : Fin M.B.card) : Node := ⟨31+j.val,by have h := size_eq M.B M.sep; omega⟩
def term (M : Mask) (i : Fin (Size M.B)) : Node := ⟨31+M.B.card+i.val,by have h := size_eq M.B M.sep; omega⟩
def index (M : Mask) (i : Fin 9) (hi : i∈M.B) : Fin M.B.card := (M.B.orderIsoOfFin rfl).symm ⟨i,hi⟩
theorem index_ok (M : Mask) (i : Fin 9) (hi : i∈M.B) : doubleHead M (index M i hi)=i := by
  change ((M.B.orderIsoOfFin rfl) ((M.B.orderIsoOfFin rfl).symm ⟨i,hi⟩)).val=i
  simp
def src (M : Mask) (i : Fin (Size M.B)) : Node :=
  if h : start M.B i∈M.B then extra M (index M (start M.B i) h) else outer (start M.B i)
abbrev rods (M : Mask) := 51+2*M.B.card+Size M.B

def edges (M : Mask) (labels : Fin 11→Fin 3→Fin 11) (e : Fin (rods M)) : Node×Node :=
  if h : e.val<51 then edgesFor labels ⟨e.val,by omega⟩
  else if k : e.val<51+2*M.B.card then
    let j : Fin M.B.card := ⟨(e.val-51)/2,by omega⟩
    let i := doubleHead M j
    (outer (if (e.val-51)%2=0 then i else finRotate 9 i),extra M j)
  else
    let i : Fin (Size M.B) := ⟨e.val-(51+2*M.B.card),by have he := e.isLt; change e.val < 51+2*M.B.card+Size M.B at he; omega⟩
    (src M i,term M i)

def bill (M : Mask) {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n) (e : Fin (rods M)) : ℝ :=
  if h : e.val<51+2*M.B.card then 1 else
    let i : Fin (Size M.B) := ⟨e.val-(51+2*M.B.card),by have he := e.isLt; change e.val < 51+2*M.B.card+Size M.B at he; omega⟩
    radiusLeg (mode M.B i) (radial (d (o (start M.B i)))) ^2

def place {n : ℕ} (M : Mask) (d : Fin n→Point) (o : Fin 9→Fin n)
    (s f : Fin 11→Point) (w : Fin 9→Point) (j : Node) : Point :=
  if h : j.val<31 then placement s f w j else if h : j.val<31+M.B.card then
    vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (d (o (doubleHead M ⟨j.val-31,by omega⟩)))
  else anchor (grouped M.B (d ∘ o) w ⟨j.val-(31+M.B.card),by have h := size_eq M.B M.sep; omega⟩)

theorem extra_at {n : ℕ} (M : Mask) (d : Fin n→Point) (o : Fin 9→Fin n)
    (s f : Fin 11→Point) (w : Fin 9→Point) (j : Fin M.B.card) :
    place M d o s f w (extra M j)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (d (o (doubleHead M j))) := by
  simp [place,extra,show 31+j.val<31+M.B.card by omega]

theorem term_at {n : ℕ} (M : Mask) (d : Fin n→Point) (o : Fin 9→Fin n)
    (s f : Fin 11→Point) (w : Fin 9→Point) (j : Fin (Size M.B)) :
    place M d o s f w (term M j)=anchor (grouped M.B (d ∘ o) w j) := by
  simp [place,term,show ¬31+M.B.card+j.val<31 by omega]

theorem outer_at {n : ℕ} (M : Mask) (d : Fin n→Point) (o : Fin 9→Fin n)
    (s f : Fin 11→Point) (w : Fin 9→Point) (i : Fin 9) :
    place M d o s f w (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i) := by
  simp only [place,show (outer i).val<31 by change 22+i.val<31; omega,dite_eq_left,at_outer]

theorem src_at {n : ℕ} (M : Mask) (d : Fin n→Point) (o : Fin 9→Fin n)
    (s f : Fin 11→Point) (w : Fin 9→Point) (j : Fin (Size M.B)) :
    place M d o s f w (src M j)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (grouped M.B (d ∘ o) w j) := by
  have h := (numbering M.B M.sep).2.2.2.1 j
  by_cases b : start M.B j∈M.B
  · simp only [src,b,dite_eq_left,extra_at,index_ok,grouped,endpoints,h.1,mode,decide_true,ite_true,Function.comp_apply]
  · unfold src
    rw [dite_eq_right b,outer_at]
    simp only [grouped,endpoints,h.1,mode,b,decide_false,Bool.false_eq_true,ite_false]

/-- Forty nodes suffice for a grouped source: the two W-to-owner rods
per actual double and one actual radial rod per group follow the original
51 center/face/outer rods. All may be priced on one placement. -/
def Network {n : ℕ} (M : Mask) (d : Fin n→Point) (o : Fin 9→Fin n) (labels : Fin 11→Fin 3→Fin 11) : Prop :=
  ∃ (w : Fin 9→Point) (z : Node→Point),
    let c := grouped M.B (d ∘ o) w
    let V := fun i => radial (d (o (start M.B i)))
    (∀ i,z (term M i)=anchor (c i)) ∧ (∀ i,0<length (c i)) ∧ (∑ i,gap c i)=2*Real.pi ∧
    (∀ i,|gap c i|≤half (mode M.B i) (V i)+half (mode M.B (finRotate (Size M.B) i)) (V (finRotate (Size M.B) i))) ∧
    (∀ i,|gap c i|≤(maxHalf (mode M.B i):ℝ)+maxHalf (mode M.B (finRotate (Size M.B) i))) ∧
    (∀ e : Fin (rods M),sqDist (z (edges M labels e).1) (z (edges M labels e).2)≤bill M d o e) ∧
    Real.pi-((18-Size M.B:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (V i)

theorem realize {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (v : Fin 11→Fin n) (o : Fin 9→Fin n) (labels : Fin 11→Fin 3→Fin 11)
    (faces : ∀ i,Finset.univ.image (fun a => v (labels i a))∈D.labels.1)
    (sep : ∀ i∈duplicates o,slot i 1∉duplicates o)
    (circle : GroupCircle d r (fun i => v (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell i)) o) :
    Network ⟨duplicates o,sep⟩ d o labels := by
  let M : Mask := ⟨duplicates o,sep⟩
  obtain ⟨w,original,pos,wind,cap,win,legs,foot,shared⟩ := circle
  have make (i : Fin 11) : ∃ p : Point,∀ k,sqDist (d (v (labels i k))) p≤r^2 := by
    obtain ⟨p,_,hp⟩ := D.face_rods L.covering (faces i)
    exact ⟨p,fun k => (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).1⟩
  choose f hf using make
  let z := place M d o (d ∘ v) f w
  have hr := cover_radius_pos L.covering
  have qr : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := ((lt_div_iff₀ hr).mp (scaled_target hr hu)).le
  have scaled {x y : Point} (h : sqDist x y≤r^2) : sqDist (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) x) (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) y)≤1 := by
    rw [sqDist_vsmul]
    have q0 : 0≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]
    have z := pow_le_pow_left₀ (mul_nonneg q0 hr.le) qr 2
    rw [mul_pow] at z
    linarith only [z,mul_le_mul_of_nonneg_left h (sq_nonneg (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))]
  refine ⟨w,z,fun j => term_at _ _ _ _ _ _ _,pos,wind,cap,win,?_,foot⟩
  intro e
  change sqDist (z (edges M labels e).1) (z (edges M labels e).2) ≤ bill M d o e
  by_cases first : e.val<51
  · have low : e.val<51+2*M.B.card := by omega
    by_cases central : e.val<33
    · unfold edges bill
      rw [dite_eq_left first,dite_eq_left low]
      simp only [edgesFor,dite_eq_left central]
      have oldC (i : Fin 11) : z (center i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (d (v i)) := by
        simp only [z,place,show (center i).val<31 by change i.val<31; omega,dite_eq_left,at_center,Function.comp_apply]
      have oldI (i : Fin 11) : z (inner i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (f i) := by
        simp only [z,place,show (inner i).val<31 by change 11+i.val<31; omega,dite_eq_left,at_inner]
      rw [oldC,oldI]; exact scaled (hf _ _)
    · let i : Fin 9 := ⟨(e.val-33)/2,by omega⟩
      have oldC (j : Fin 9) : z (center (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell j))=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (d (v (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell j))) := by
        simp only [z,place,show (center (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell j)).val<31 by change j.val<31; omega,dite_eq_left,at_center,Function.comp_apply]
      by_cases parity : (e.val-33)%2=0
      · simpa only [edges,dite_eq_left first,edgesFor,dite_eq_right central,ite_eq_left parity,oldC,z,outer_at,bill,dite_eq_left low] using
          scaled (original i).2.1
      · simpa only [edges,dite_eq_left first,edgesFor,dite_eq_right central,ite_eq_right parity,oldC,z,outer_at,bill,dite_eq_left low] using
          scaled (original i).2.2.1
  · by_cases middle : e.val<51+2*M.B.card
    · let j : Fin M.B.card := ⟨(e.val-51)/2,by omega⟩
      let i := doubleHead M j
      have bi : i∈duplicates o := Finset.orderEmbOfFin_mem _ _ _
      have eq : o i=o (finRotate 9 i) := (Finset.mem_filter.mp bi).2
      have A : sqDist (w i) (d (o i))≤r^2 := by rw [sqDist_swap]; exact (original i).2.2.2
      have B : sqDist (w (finRotate 9 i)) (d (o i))≤r^2 := by rw [eq,sqDist_swap]; exact (original _).2.2.2
      by_cases parity : (e.val-51)%2=0
      · simpa only [edges,dite_eq_right first,dite_eq_left middle,ite_eq_left parity,z,outer_at,extra_at,bill,i,j] using scaled A
      · simpa only [edges,dite_eq_right first,dite_eq_left middle,ite_eq_right parity,z,outer_at,extra_at,bill,i,j] using scaled B
    · let i : Fin (Size M.B) := ⟨e.val-(51+2*M.B.card),by have he := e.isLt; change e.val < 51+2*M.B.card+Size M.B at he; omega⟩
      simpa only [edges,dite_eq_right first,dite_eq_right middle,z,src_at,term_at,bill,i] using legs i

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
