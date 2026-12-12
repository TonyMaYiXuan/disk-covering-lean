module

public import DiskCovering.N29.Lower.B17.Fan.Central
meta import DiskCovering.N29.Lower.B17.Fan.Central

@[expose] public section

section
section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
def rows : List Payment := [
  ⟨27,17,18,19,-9333,-4779,-9333,0,0,0,(7883151035737456339500440893143657899651009/13107200000000000000000000000000000000000000)⟩,
  ⟨28,17,19,27,4178,6200,4779,0,0,-18668,(128129635024965792716050240787230063479301477/65536000000000000000000000000000000000000000)⟩,
  ⟨29,17,26,27,-2443,-6200,-12447,0,0,-18668,(5680030271207653239642637500355430308886369/6553600000000000000000000000000000000000000)⟩,
  ⟨30,19,20,27,1118,-4178,-9333,0,0,-18668,(74006859278646730973637634160646856785306069/65536000000000000000000000000000000000000000)⟩,
  ⟨31,20,21,22,-12447,-11146,-12447,0,0,0,(44729826716843823955499017044544655984867/204800000000000000000000000000000000000000)⟩,
  ⟨32,20,22,28,8882,7938,11146,0,0,-12132,(74465819440713865313841521527707290949798563/32768000000000000000000000000000000000000000)⟩,
  ⟨33,20,27,28,-2783,-7938,-1118,0,-18668,-12132,(83412797992190953259738958920602832167818079/65536000000000000000000000000000000000000000)⟩,
  ⟨34,22,23,28,-4263,-8882,-12232,0,0,-12132,(43941864593095929693556620817982220561622897/65536000000000000000000000000000000000000000)⟩,
  ⟨35,23,24,28,2265,4263,-6433,0,0,-12132,(94296875962329547461564458078861001375214321/65536000000000000000000000000000000000000000)⟩,
  ⟨36,24,25,28,-2265,-2265,-9333,0,0,-12132,(66430481477030420996640679480830042761339143/65536000000000000000000000000000000000000000)⟩,
  ⟨37,25,26,27,2443,-1273,-9333,0,0,-18668,(82397208586700732633323714584231092729719689/65536000000000000000000000000000000000000000)⟩,
  ⟨38,25,27,28,2783,2265,1273,0,-18668,-12132,(118958409730116004421346107215461286479114881/65536000000000000000000000000000000000000000)⟩,
  ⟨17,17,18,2,0,0,9333,0,0,0,(72777868861925208462132936050087954871743113/65536000000000000000000000000000000000000000)⟩,
  ⟨18,18,19,3,0,0,9333,0,0,0,(72777868861925208462132936050087954871743113/65536000000000000000000000000000000000000000)⟩,
  ⟨19,19,20,4,0,0,9333,0,0,0,(72777868861925208462132936050087954871743113/65536000000000000000000000000000000000000000)⟩,
  ⟨20,20,21,4,0,0,12447,0,0,0,(78727027843322114123062909468487991319573667/65536000000000000000000000000000000000000000)⟩,
  ⟨21,21,22,6,0,0,12447,0,0,0,(78727027843322114123062909468487991319573667/65536000000000000000000000000000000000000000)⟩,
  ⟨22,22,23,7,0,0,12232,0,0,0,(19576998984708163142413328496456739282940713/16384000000000000000000000000000000000000000)⟩,
  ⟨23,23,24,10,0,0,6433,0,0,0,(67489117117244701421343768927128649250550613/65536000000000000000000000000000000000000000)⟩,
  ⟨24,24,25,12,0,0,9333,0,0,0,(72777868861925208462132936050087954871743113/65536000000000000000000000000000000000000000)⟩,
  ⟨25,25,26,15,0,0,9333,0,0,0,(72777868861925208462132936050087954871743113/65536000000000000000000000000000000000000000)⟩,
  ⟨26,26,17,0,0,0,12447,0,0,0,(78727027843322114123062909468487991319573667/65536000000000000000000000000000000000000000)⟩]
def links : List Link := [
  ⟨17,[0,2,18,19,27,26,0],[1,17,27,28,29,26]⟩,
  ⟨18,[2,3,19,17,2],[2,18,27,17]⟩,
  ⟨19,[3,4,20,27,17,18,3],[3,19,30,28,27,18]⟩,
  ⟨20,[4,21,22,28,27,19,4],[20,31,32,33,30,19]⟩,
  ⟨21,[4,5,6,22,20,4],[4,5,21,31,20]⟩,
  ⟨22,[6,7,23,28,20,21,6],[6,22,34,32,31,21]⟩,
  ⟨23,[7,8,9,10,24,28,22,7],[7,8,9,23,35,34,22]⟩,
  ⟨24,[10,11,12,25,28,23,10],[10,11,24,36,35,23]⟩,
  ⟨25,[12,13,14,15,26,27,28,24,12],[12,13,14,25,37,38,36,24]⟩,
  ⟨26,[0,17,27,25,15,16,0],[26,29,37,25,15,16]⟩,
  ⟨27,[17,19,20,28,25,26,17],[28,30,33,38,37,29]⟩,
  ⟨28,[20,22,23,24,25,27,20],[32,34,35,36,38,33]⟩]
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
end

/-! The entire shell-angle balance of the actual clipped triangulation. The
same physical angles are evaluated on 22 inside faces and twelve complete
original stars. Their multiset identity also holds for reflected embeddings. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample

abbrev Key := Nat × Nat × Nat
def key (z x y : Nat) : Key := (z,min x y,max x y)
noncomputable def amt (p : Nat→Point) (q : Key) := corner (p q.1) (p q.2.1) (p q.2.2)
theorem key_amount (p : Nat→Point) (z a b : Nat) : amt p (key z a b)=corner (p z) (p a) (p b) := by
  rcases le_total a b with le | le
  · simp [amt,key,min_eq_left le,max_eq_right le]
  · simp [amt,key,min_eq_right le,max_eq_left le,corner,Geometry.Basic.VectorAngle.angle_symm]

def Link.keys (s : Link) := (List.range s.ids.length).map fun i =>
  key s.center (s.vertices.getD i 0) (s.vertices.getD (i+1) 0)

def Payment.keys (q : Payment) := [key q.a q.b q.c,key q.b q.c q.a,key q.c q.a q.b]
def betaFor (w : List Int) := (1::ordinary).map fun j => key ((fs w j).getD 0 0) (chord j).1 (chord j).2
def gammaFor (R : List Payment) := (R.filter (fun P => decide (P.id<27))).map fun P => key P.c P.a P.b
def betaKeys := betaFor word
def gammaKeys := gammaFor rows

def angleBook (w : List Int) (R : List Payment) (S : List Link) := decide (
    (∀ q∈R,q.valid w=true) ∧ (∀ s∈S,s.valid w=true) ∧ S.length=12 ∧ R.length=22 ∧
    ((S.flatMap Link.keys)++gammaFor R).Perm (betaFor w++R.flatMap Payment.keys))

theorem original_rows : (∀ q∈rows,q.valid word=true) ∧ (∀ s∈links,s.valid word=true) ∧
    links.length=12 ∧ rows.length=22 ∧
    ((links.flatMap Link.keys)++gammaKeys).Perm (betaKeys++rows.flatMap Payment.keys) := by native_decide

theorem sum_flat {α β : Type} (xs : List α) (f : α→List β) (g : β→ℝ) :
    ((xs.flatMap f).map g).sum=(xs.map (fun i => ((f i).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem sum_const_bound {α : Type} (xs : List α) (f : α→ℝ) (a : ℝ) (h : ∀ v∈xs,a≤f v) :
    (xs.length:ℝ)*a≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun v hv => h v (by simp [hv]))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,add_mul,one_mul]
    linarith only [head,tail]

theorem sum_const_eq {α : Type} (xs : List α) (f : α→ℝ) (a : ℝ) (h : ∀ v∈xs,f v=a) :
    (xs.map f).sum=(xs.length:ℝ)*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun v hv => h v (by simp [hv]))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,add_mul,one_mul,head,tail]
    ring

theorem Link.eval (p : Nat→Point) (s : Link) : (s.keys.map (amt p)).sum=s.sweep p := by
  let term (i : Nat) := corner (p s.center) (p (s.vertices.getD i 0)) (p (s.vertices.getD (i+1) 0))
  have sum (n : Nat) : ((List.range n).map term).sum=∑ i∈Finset.range n,term i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  simpa only [Link.keys,Link.sweep,Geometry.Rod.PositiveCycle.total,List.map_map,Function.comp_def,key_amount,term,corner] using sum s.ids.length

/-- The original twelve complete links and angle sums of the 22 nondegenerate
inside faces imply the conservative seam-angle inequality used in the score. -/
theorem seam_current {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} {rs : List Payment} {lsIn : List Link} (book : angleBook w rs lsIn=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs w j.val) ∈ K.1) :
    2*Real.pi+((gammaFor rs).map (amt (scaled d label))).sum≤
      ((1::ordinary).map (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle w (scaled d label))).sum := by
  let p := scaled d label
  obtain ⟨qr,ls,ln,rn,perm⟩ := of_decide_eq_true book
  let f (s : Link) := (s.keys.map (amt p)).sum
  let g (q : Payment) := (q.keys.map (amt p)).sum
  have all := sum_const_bound lsIn f (2*Real.pi) (fun s hs => by
    dsimp only [f]; rw [Link.eval];exact s.actual_sweep L freq real (ls s hs))
  have inner := sum_const_eq rs g Real.pi (fun q hq => by
    have chart := q.actual_chart L freq cap real (qr q hq)
    simp only [g,Payment.keys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,key_amount]
    simpa only [add_assoc] using chart.1)
  have eq := (perm.map (amt p)).sum_eq
  simp only [List.map_append,List.sum_append,sum_flat] at eq
  change (lsIn.map f).sum+_= _+(rs.map g).sum at eq
  rw [inner,rn] at eq
  rw [ln] at all
  have beta : ((betaFor w).map (amt p)).sum=((1::ordinary).map (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle w p)).sum := by
    simp only [betaFor,List.map_map,Function.comp_def,key_amount,corner]
    rfl
  rw [beta] at eq
  change 2*Real.pi+((gammaFor rs).map (amt p)).sum≤
    ((1::ordinary).map (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle w p)).sum
  norm_num only [Nat.cast_ofNat] at all eq
  linarith only [all,eq]

theorem seam_angles {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs word j.val) ∈ K.1) :
    2*Real.pi+(gammaKeys.map (amt (scaled d label))).sum≤
      ((1::ordinary).map (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle word (scaled d label))).sum :=
  seam_current (w:=word) (rs:=rows) (lsIn:=links) (decide_eq_true original_rows) L freq cap real

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
end

/-! Exact cancellation of original disk 8 prices. Directed face area, edge
lengths and corner angles are evaluated on the same scaled 29 sites. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
open Geometry.Basic (cross length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample Geometry.Wheel.WheelTriangleGeometry

abbrev FEdge := Nat × Nat
def undirected (a b : Nat) : FEdge := (min a b,max a b)
def Payment.rodTerms (s : Payment) := [(undirected s.b s.c,s.wa),(undirected s.c s.a,s.wb),(undirected s.a s.b,s.wc)]
def posTerms (s : Payment) := s.rodTerms.filterMap (fun (e,z) => if 0<z then some (e,z.natAbs) else none)
def negTerms (s : Payment) := s.rodTerms.filterMap (fun (e,z) => if z<0 then some (e,z.natAbs) else none)
def Payment.deep (s : Payment) := (s.keys.zip [s.da,s.db,s.dc]).filterMap fun (x,z) =>
  if z<0 then some (x,z.natAbs) else none
def Payment.seam (s : Payment) : List Key := if s.id<27 then [key s.c s.a s.b] else []
def Payment.edges (s : Payment) := let v := triangleEdges [s.a,s.b,s.c]
  if s.id<27 ∨ s.id=29 ∨ s.id=33 then reverse v else v
def outerFor (w : List Int) := (1::ordinary).flatMap (fun j => triangleEdges (fs w j))
def dartsFor (w : List Int) (R : List Payment) := rim++reverse (outerFor w++R.flatMap Payment.edges)
def outerEdges := outerFor word
def darts := dartsFor word rows
def leftDeep := links[10]!
def rightDeep := links[11]!
def sided (s : Link) (k : Nat) := s.keys.map (fun x => (x,k))

def scoreBook (w : List Int) (rs : List Payment) (lsIn : List Link) := decide (
    (dartsFor w rs).Perm (reverse (dartsFor w rs)) ∧
    (rs.flatMap posTerms).Perm (rs.flatMap negTerms) ∧
    (rs.flatMap Payment.deep).Perm (sided lsIn[10]! 18668++sided lsIn[11]! 12132) ∧
    (rs.flatMap Payment.seam).Perm (gammaFor rs) ∧ lsIn[10]!∈lsIn ∧ lsIn[11]!∈lsIn ∧
    (rs.map Payment.cap).sum-(2*(31415/10000)*(18668+12132)/100000:ℚ)<upper+1/10000)

theorem labels : darts.Perm (reverse darts) ∧
    (rows.flatMap posTerms).Perm (rows.flatMap negTerms) ∧
    (rows.flatMap Payment.deep).Perm (sided leftDeep 18668++sided rightDeep 12132) ∧
    (rows.flatMap Payment.seam).Perm gammaKeys ∧
    leftDeep∈links ∧ rightDeep∈links ∧
    (rows.map Payment.cap).sum-(2*(31415/10000)*(18668+12132)/100000:ℚ)<
      upper+1/10000 := by native_decide

noncomputable def area (p : Nat→Point) (s : Payment) := triangleArea (p s.a) (p s.b) (p s.c)
noncomputable def rod (p : Nat→Point) (x : FEdge × Nat) := (x.2:ℝ)*sqDist (p x.1.1) (p x.1.2)
noncomputable def deepAngle (p : Nat→Point) (x : Key × Nat) := (x.2:ℝ)*amt p x.1
noncomputable def localScore (p : Nat→Point) (s : Payment) :=
  area p s+(((posTerms s).map (rod p)).sum-((negTerms s).map (rod p)).sum)/100000+
    (s.deep.map (deepAngle p)).sum/100000-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*(s.seam.map (amt p)).sum

private theorem sum_le {α : Type} (xs : List α) (f g : α→ℝ) (h : ∀ v∈xs,f v≤g v) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun v m => h v (by simp [m])))

theorem body_current {w : List Int} {rs : List Payment} {lsIn : List Link} (book : scoreBook w rs lsIn=true) (p : Nat→Point) : flux p rim-((1::ordinary).map (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.face w p)).sum≤(rs.map (area p)).sum := by
  have h := ((of_decide_eq_true book).1.map (fun e => cross (p e.1) (p e.2)/2)).sum_eq
  change flux p (dartsFor w rs)=flux p (reverse (dartsFor w rs)) at h
  rw [reversed] at h
  unfold dartsFor at h
  rw [flux_append,reversed,flux_append] at h
  have ext : flux p (outerFor w)=((1::ordinary).map (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.face w p)).sum := flat_flux p _ _
  have terms (s : Payment) : flux p s.edges≤area p s := by
    unfold Payment.edges
    split
    · rw [reversed];exact (neg_le_abs _).trans_eq (triangle_abs p _)
    · exact (le_abs_self _).trans_eq (triangle_abs p _)
  have bounds := sum_le rs (fun s => flux p s.edges) (area p) (fun s _ => terms s)
  rw [ext,flat_flux] at h
  linarith only [bounds,h]

theorem body (p : Nat→Point) : flux p rim-((1::ordinary).map (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.face word p)).sum≤(rows.map (area p)).sum :=
  body_current (w:=word) (rs:=rows) (lsIn:=links) (decide_eq_true labels) p

theorem score_current {w : List Int} {rs : List Payment} {lsIn : List Link} (book : scoreBook w rs lsIn=true) (p : Nat→Point) :
    (rs.map (localScore p)).sum=(rs.map (area p)).sum+
      (18668*(lsIn[10]!).sweep p+12132*(lsIn[11]!).sweep p)/100000-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*((gammaFor rs).map (amt p)).sum := by
  let total (f : Payment→List (FEdge × Nat)) (xs : List Payment) := ((xs.flatMap f).map (rod p)).sum
  have form (xs : List Payment) : (xs.map (localScore p)).sum=(xs.map (area p)).sum+
      (total posTerms xs-total negTerms xs)/100000+((xs.flatMap Payment.deep).map (deepAngle p)).sum/100000-
      (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*((xs.flatMap Payment.seam).map (amt p)).sum := by
    induction xs with
    | nil => simp [total]
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,total] at ih ⊢
      rw [ih];unfold localScore;ring
  obtain ⟨_,pr,depth,sm,_⟩ := of_decide_eq_true book
  have rodBalance := (pr.map (rod p)).sum_eq
  have deepBalance := (depth.map (deepAngle p)).sum_eq
  have seamBalance := (sm.map (amt p)).sum_eq
  have multiple (xs : List Key) (k : Nat) :
      ((xs.map (fun x => (x,k))).map (deepAngle p)).sum=(k:ℝ)*(xs.map (amt p)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,deepAngle]
  simp only [List.map_append,List.sum_append,sided,multiple,Link.eval] at deepBalance
  rw [form];dsimp only [total];rw [rodBalance,deepBalance,seamBalance];norm_num

theorem score_sum (p : Nat→Point) :
    (rows.map (localScore p)).sum=(rows.map (area p)).sum+
      (18668*leftDeep.sweep p+12132*rightDeep.sweep p)/100000-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*(gammaKeys.map (amt p)).sum :=
  score_current (w:=word) (rs:=rows) (lsIn:=links) (decide_eq_true labels) p

/-- A uniform per-face tolerance of 0.004 fits strictly within this word's
coalesced 16-state product. All global curvature and both deep charges below
use the complete original stars of the same family. -/
theorem current_tolerance (tol : ℝ) {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} {rs : List Payment} {lsIn : List Link} (book : scoreBook w rs lsIn=true) (angles : angleBook w rs lsIn=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs w j.val) ∈ K.1)
    (prices : ∀ q∈rs,localScore (scaled d label) q≤(q.cap:ℝ)+tol) :
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.interior w (scaled d label) < (upper:ℝ)+1/10000+22*tol := by
  let p := scaled d label
  have loc := sum_le rs (localScore p) (fun s => (s.cap:ℝ)+tol) prices
  have sum (xs : List Payment) : (xs.map (fun s => (s.cap:ℝ)+tol)).sum=((xs.map Payment.cap).sum:ℚ)+(xs.length:ℝ)*tol := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,Rat.cast_add,ih];ring
  rw [score_current book,sum,(of_decide_eq_true angles).2.2.2.1] at loc
  obtain ⟨_,_,_,_,hl,hr,bound⟩ := of_decide_eq_true book
  have l := (lsIn[10]!).actual_sweep L freq real ((of_decide_eq_true angles).2.1 _ hl)
  have r' := (lsIn[11]!).actual_sweep L freq real ((of_decide_eq_true angles).2.1 _ hr)
  have last : ((rs.map Payment.cap).sum:ℝ)-2*(31415/10000)*(18668+12132)/100000<(upper:ℝ)+1/10000  := by
    have h := (Rat.cast_lt.mpr bound : (↑(_ : ℚ) : ℝ) < ↑(_ : ℚ))
    push_cast at h
    norm_num at h ⊢
    exact h
  have seam := seam_current angles L freq cap real
  have b := body_current book p
  change flux p rim-_- (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*(_-2*Real.pi)<_
  simp only [Rat.cast_list_sum, List.map_map, Function.comp_def] at last
  simp only [getElem!_def] at l r'
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,getElem!_def] at loc
  simp only [List.map_cons,List.sum_cons] at b seam
  dsimp only [p] at loc b ⊢
  norm_num [DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta] at loc ⊢
  linarith only [loc,b,seam,l,r',last,Real.pi_gt_d4]

theorem current_bound {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} {rs : List Payment} {lsIn : List Link} (book : scoreBook w rs lsIn=true) (angles : angleBook w rs lsIn=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs w j.val) ∈ K.1)
    (prices : ∀ q∈rs,localScore (scaled d label) q≤(q.cap:ℝ)+1/250) :
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.interior w (scaled d label) < (upper:ℝ)+881/10000 := by
  have bound := current_tolerance (1/250) book angles L freq cap real prices
  linarith only [bound]

theorem from_local {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs word j.val) ∈ K.1)
    (prices : ∀ q∈rows,localScore (scaled d label) q≤(q.cap:ℝ)+1/250) :
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.interior word (scaled d label) < (upper:ℝ)+881/10000 :=
  current_bound (w:=word) (rs:=rows) (lsIn:=links) (decide_eq_true labels) (decide_eq_true original_rows) L freq cap real prices

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
