module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open NineAnnulus.Chart DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

abbrev Site := Fin 69
abbrev Edge := Site × Site
def pin (j : Fin 17) : Site := ⟨52+j.val,by omega⟩
def center : Mark → Site
  | .inl j => ⟨51-j.val,by omega⟩
  | .inr i => ⟨34-i.val,by omega⟩
def witness (i : ℕ) : Site := ⟨25-i,by omega⟩
def pins := (List.finRange 17).map fun j=>(pin j,pin (pos17 (j.val+1)))
def owners := (List.finRange 17).map fun j=>(center (owner j.val),center (owner (j.val+1)))
def shells := (List.finRange 9).map fun i=>(center (shell i.val),center (shell (i.val+1)))
def legs (w : Word) : List Edge :=
  (List.finRange 17).flatMap (fun j=>[(pin j,center (owner j.val)),(pin j,center (owner (j.val+1)))]) ++
    (faces w).zipIdx.flatMap fun t=>
      [(witness t.2,center t.1.1),(witness t.2,center t.1.2.1),(witness t.2,center t.1.2.2)]
def faceCapQ : ℚ := 12990381057/10^10
def outerCap : ℚ := 41*faceCapQ-1/3
def rimCap : ℚ := 15*faceCapQ-1/3

structure Price where
  grid : ℕ
  rods : Array ℕ
  diagonal : Array ℤ
  outside : ℕ
  inside : ℕ
  deriving Inhabited


def readScaledPriceCS : StateT Exact.Certificate.CompactStream.Cursor Option Price := do
  let g ← Exact.Certificate.CompactStream.readNat
  let sp ← Exact.Certificate.CompactStream.readNat
  if sp == 0 then fun _ => none else
  let rods ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat
  let diag ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt
  let ov ← Exact.Certificate.CompactStream.readNat
  let iv ← Exact.Certificate.CompactStream.readNat
  let z : ℤ := (sp : ℤ)
  return ⟨g, rods, diag.map (· * z), ov, iv⟩

def decodeScaledPricesCS (p : Exact.Certificate.CompactStream.Payload) : Array Price :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readScaledPriceCS)).getD [] |>.toArray

def areaRow (edges : List Edge) (p cap : ℚ) : Row 69 :=
  ⟨Classification.UnifiedKernels.OriginalTerms.polygon 0 edges,p,0,cap,false⟩
def system (w : Word) (p : Price) : List (Row 69) :=
  (((legs w).zip p.rods.toList).map fun (e,k)=>rodRow e.1 e.2 ((k:ℚ)/p.grid) 1) ++
    ((List.finRange 17).map fun j=>pinRow (pin j) ((p.diagonal.getD j.val 0:ℚ)/2^32)) ++
    [areaRow owners ((p.outside:ℚ)/p.grid) outerCap,areaRow shells ((p.inside:ℚ)/p.grid) rimCap]
def objective := Classification.UnifiedKernels.OriginalTerms.polygon 0 pins

def accept (ds : Digits) (p : Price) : Bool :=
  decide (0<p.grid ∧ p.grid≤1024 ∧ p.rods.size=112 ∧ p.diagonal.size=17 ∧ (legs (word ds)).length=112) &&
    Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor (system (word ds) p) objective

def receipts (prices : Array Price) : List ℕ→List Digits→Bool
  | [],[]=>true
  | i::is,w::ws=>(prices[i]?.any (accept w)) && receipts prices is ws
  | _,_=>false
def paidBlock (prices : Array Price) (h : ℕ) (selected : Array ℕ) :=
  receipts prices selected.toList (charged h)

theorem lookup {prices : Array Price} {ids : List ℕ} {ws : List Digits}
    (ok : receipts prices ids ws=true) {ds : Digits} (mem : ds∈ws) : ∃p,accept ds p=true := by
  induction ids generalizing ws with
  | nil => cases ws <;> simp_all [receipts]
  | cons i is ih =>
    cases ws with
    | nil => simp at mem
    | cons w ws =>
      obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|later
      · cases found:prices[i]? with
        | none => simp [found] at head
        | some p => exact ⟨p,by simpa only [found,Option.any_some] using head⟩
      · exact ih tail later

noncomputable section
variable {w : Word} {t : ℝ} (T : Realized w t)

def point (v : Site) : Point :=
  if h : 52≤v.val then T.pin ⟨v.val-52,by omega⟩
  else if h : 35≤v.val then T.center (.inl ⟨51-v.val,by omega⟩)
  else if h : 26≤v.val then T.center (.inr ⟨34-v.val,by omega⟩)
  else T.witness ⟨25-v.val,by omega⟩

theorem pin_at (j : Fin 17) : point T (pin j)=T.pin j := by simp [point,pin]
theorem center_at (a : Mark) : point T (center a)=T.center a := by
  rcases a with j|i
  · have h:=j.isLt
    dsimp only [point,center]
    split_ifs <;> first | omega | (congr 2;apply Fin.ext;dsimp;omega)
  · have h:=i.isLt
    dsimp only [point,center]
    split_ifs <;> first | omega | (congr 2;apply Fin.ext;dsimp;omega)
theorem witness_at (i : Fin 26) : point T (witness i.val)=T.witness i := by
  have h:=i.isLt
  dsimp only [point,witness]
  split_ifs <;> first | omega | (congr 1;apply Fin.ext;dsimp;omega)

theorem paid_leg (e : Edge) (he : e∈legs w) : sqDist (point T e.1) (point T e.2)≤t^2:=by
  rcases List.mem_append.mp he with bp|face
  · obtain ⟨j,_,eq⟩:=List.mem_flatMap.mp bp
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using eq :
      e=(pin j,center (owner j.val)) ∨ e=(pin j,center (owner (j.val+1)))) with rfl|rfl
    · simpa only [pin_at,center_at] using (T.pins j).1
    · simpa only [pin_at,center_at] using (T.pins j).2
  · obtain ⟨⟨tri,k⟩,mem,leg⟩:=List.mem_flatMap.mp face
    obtain ⟨fit,tri_eq⟩:=List.mem_zipIdx' mem
    let i : Fin 26:=⟨k,T.count ▸ fit⟩
    have actual : (faces w).get (i.cast T.count.symm)=tri:=tri_eq.symm
    have bound (a : Mark) (h : a∈[tri.1,tri.2.1,tri.2.2]) :
        sqDist (point T (witness k)) (point T (center a))≤t^2:=by
      change sqDist (point T (witness i.val)) (point T (center a))≤t^2
      rw [witness_at,center_at]; exact T.rods i a (actual.symm ▸ h)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at leg
    rcases leg with rfl|rfl|rfl <;> apply bound <;> simp

private theorem polygonValue {n : ℕ} (f g : Fin n→Site) :
    eval (point T) (Classification.UnifiedKernels.OriginalTerms.polygon 0 ((List.finRange n).map fun j=>(f j,g j)))=
      (∑j,cross (point T (f j)) (point T (g j)))/2 := by
  rw [Classification.UnifiedKernels.OriginalTerms.eval_polygon,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,Rat.cast_zero,zero_div,zero_mul,add_zero,←Finset.sum_div]

theorem physical_rows {ds : Digits} (p : Price) (T : Realized (word ds) t)
    (pos : 0≤t) (cap : t≤upperRadius) : ∀ r∈system (word ds) p,Realizes upperRadiusQ (point T) r := by
  have sq:t^2≤(upperRadiusQ:ℝ)^2:=pow_le_pow_left₀ pos cap 2
  have outerBound : eval (point T) (Classification.UnifiedKernels.OriginalTerms.polygon 0 owners)≤(outerCap:ℝ)*(upperRadiusQ:ℝ)^2:=by
    rw [owners,polygonValue];simp only [center_at]
    apply le_trans _ (mul_le_mul_of_nonneg_left sq (by norm_num [outerCap,faceCapQ]))
    have h:=T.owners
    norm_num [outerCap,faceCapQ,DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.faceCap] at h ⊢
    linarith only [h]
  have rimBound : eval (point T) (Classification.UnifiedKernels.OriginalTerms.polygon 0 shells)≤(rimCap:ℝ)*(upperRadiusQ:ℝ)^2:=by
    rw [shells,polygonValue];simp only [center_at]
    apply le_trans _ (mul_le_mul_of_nonneg_left sq (by norm_num [rimCap,faceCapQ]))
    have h:=T.shells
    norm_num [rimCap,faceCapQ,DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.faceCap] at h ⊢
    linarith only [h]
  intro r hr
  simp only [system,List.mem_append] at hr
  rcases hr with (rod|unit)|area
  · obtain ⟨⟨e,k⟩,hit,rfl⟩:=List.mem_map.mp rod
    apply rod_at_radius _ _ _ _ _ _ pos cap (by decide)
    simpa using paid_leg T e (List.of_mem_zip hit).1
  · obtain ⟨j,_,rfl⟩:=List.mem_map.mp unit
    apply pin_at_unit;rw [pin_at];exact T.unit j
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at area
    rcases area with rfl|rfl
    · simpa [Realizes,areaRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using outerBound
    · simpa [Realizes,areaRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using rimBound

theorem objective_paid : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤eval (point T) objective := by
  rw [objective,pins,polygonValue];simp only [pin_at]
  linarith only [T.anchor]

theorem eliminates {ds : Digits} (p : Price) (ok : accept ds p=true) (T : Realized (word ds) t)
    (pos : 0≤t) (cap : t≤upperRadius) : False :=
  Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor _ _ (Bool.and_eq_true_iff.mp ok).2
    (point T) (physical_rows p T pos cap) (objective_paid T)
end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees
