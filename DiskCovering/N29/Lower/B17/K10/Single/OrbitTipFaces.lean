module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipEdges
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipEdges
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical
public import DiskCovering.N29.Lower.B17.K10.ShellClusterSign

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (labels)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.OriginalArea Bridge.Classification.SeventeenBridgeCorner
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

/-- Omit either two SOO charges in the true clipped circuit, retaining their two original faces. -/
theorem two_bare (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (one : (origins D hb).card=1) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (B : Finset Slot)
    (sub : B⊆K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) (two : B.card=2) :
    (285/10:ℝ)<(∑ f∈innerRows D,area T d f)+∑ i∈B,area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
  let s:=origins D hb
  let K:=K11.Classification.SeventeenEleven.Ear.Many.kept s
  let a:=fun i=>area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)
  let v:=fun i=>wedge d (ownerAt D hb i) (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next s i))
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have packed:=(enumerate D hb P A short).1
  have listed:=all_faces D hb E packed (outer_count D hb P A short)
  have total : (∑ i∈K,a i)=∑ h∈row D 2,area T d h:=by rw [←listed,Finset.sum_image (face_injective E)]
  have ns : s.card=1:=one
  have ks:=K11.Classification.SeventeenEleven.Ear.Many.size s
  change K.card+s.card=17 at ks
  have nk : K.card=16:=by omega
  have same {H : Finset Slot} (ss : H⊆K) : K.filter (·∈H)=H :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr ss)
  have number {H : Finset Slot} (ss : H⊆K) : (∑ i∈K,if i∈H then (1:ℝ) else 0)=(H.card:ℝ) := by
    rw [←Finset.sum_filter,same ss];simp
  have each (i:Slot) (hit:i∈K) :
      10*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-v i+a i-(if i∈B then a i else 0)≤
      2208/1000-(1211/1000)*(if i∈B then 1 else 0)+(1417/1000)*(if i∈s then 1 else 0) := by
    have lower:=original_edge M coarse cap E T pos i hit (decide (i∈B))
    change 10*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-v i+(if decide (i∈B) then 0 else a i) < tariff (decide (i∈s)) (decide (i∈B)) at lower
    by_cases b:i∈B <;> by_cases j:i∈s <;> norm_num [b,j,tariff] at lower ⊢ <;> linarith only [lower]
  have bill:=Finset.sum_le_sum each
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,number sub,two,total,←Finset.sum_filter,same sub,Finset.sum_const,nk,nsmul_eq_mul] at bill
  rw [same (K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb),ns] at bill
  have weighted:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.clipped_turns D hb M
  have boundary:=graded_area D hb packed T pos
  change (∑ i∈K,v i)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f)+(∑ f∈row D 2,area T d f) at boundary
  have dis : Disjoint (row D 0) (row D 1):=Finset.disjoint_left.mpr (fun f h g=>by
    have left:=(Finset.mem_filter.mp h).2;have right:=(Finset.mem_filter.mp g).2;omega)
  rw [innerRows,Finset.sum_union dis]
  change 2*Real.pi≤∑ i∈K,K11.Classification.SeventeenEleven.Ear.Many.advance D hb i at weighted
  change _ < _+∑ i∈B,a i
  push_cast at bill
  linarith only [bill,boundary,weighted,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (choose limit)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)
open DiskCovering.Geometry.Basic (cross sqNorm vsmul vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial (sqDist_swap sqDist_vsmul)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.Geometry.Basic.OrthogonalPhase DiskCovering.Geometry.Wheel.WheelTriangleGeometry Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical BigOperators Fin.NatCast

abbrev PatchFace:=Fin 5
abbrev Station:=Fin 6
def model : PatchFace→Trio Station := ![(0,1,2),(0,2,3),(0,3,4),(0,4,1),(3,5,4)]
def mapped {α : Type} [DecidableEq α] (v : Station→α) (i : PatchFace) := verts (lift3 v (model i))
def rings (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Fin 10) (b : Bool) : Station→Fin 29 :=
  let s:=w.ear.val+j.val
  ![Central.Classification.SeventeenCentral.SourceRods.shellAt s,Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (Central.Classification.SeventeenCentral.SourceRods.read w j.val),
    Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (Central.Classification.SeventeenCentral.SourceRods.read w ((j.val+1)%10)),Central.Classification.SeventeenCentral.SourceRods.shellAt (s+1),
    Central.Classification.SeventeenCentral.SourceRods.shellAt (s+9),Central.Classification.SeventeenCentral.SourceRods.site (if b then 28 else 27)]
def booked (w : Central.Classification.SeventeenCentral.SourceRods.Word) (v : Station→Fin 29) := decide
  ((∀ f : PatchFace,∃ j : Fin 39,mapped v f=Central.Classification.SeventeenCentral.SourceRods.row w j) ∧
   (∀ f : PatchFace,((mapped v f).filter (fun i=>i.val<17)).card=if f=0 then 2 else if f=1 ∨ f=3 then 1 else 0) ∧
   mapped v 1≠mapped v 2 ∧ mapped v 2≠mapped v 3)
def intake (a b : Station→Fin 29) := (Finset.univ.image (fun i : Fin 8=>
  mapped (if i.val<4 then a else b) ((1+i.val%4:Nat):PatchFace)))
def paired (w : Central.Classification.SeventeenCentral.SourceRods.Word) (i j : Fin 10) (l r : Bool) :=
  let a:=rings w i l;let b:=rings w j r
  booked w a && booked w b && decide (mapped a 0≠mapped b 0 ∧ (intake a b).card=8)

def localSites (p : Nat→Point) (i : Fin 10):=vsub (p (10-i.val)) (p 0)
private theorem index (j : Nat) (h : j∈Finset.Icc 1 10) : 10-(vertex j).val=j := by
  have bounds:=Finset.mem_Icc.mp h
  have sub : 10-j<10:=by omega
  simp [vertex,Fin.val_natCast,Nat.mod_eq_of_lt sub];omega

private theorem charge_at (p : Nat→Point) (i : Fin 15) :
    (rod i).eval (localSites p)=sqDist (p (6+i.val/3)) (p (sites.getD i.val 0)) := by
  fin_cases i <;> norm_num [rod,sites,vertex,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,localSites,sqDist,sqNorm,vsub]

private theorem wedge3 (z : Nat→Point) (a b c : Nat):
    cross (vsub (z a) (z 0)) (vsub (z b) (z 0))+
      cross (vsub (z b) (z 0)) (vsub (z c) (z 0))+
      cross (vsub (z c) (z 0)) (vsub (z a) (z 0))=orient (z a) (z b) (z c) := by
  dsimp [orient,cross,vsub];ring

theorem five (p : Nat→Point)
    (rods : ∀ i : Fin 15,sqDist (p (6+i.val/3)) (p (sites.getD i.val 0))≤1) :
    triangleArea (p 0) (p 1) (p 2)+orient (p 0) (p 2) (p 3)/2+
    orient (p 0) (p 3) (p 4)/2+orient (p 0) (p 4) (p 1)/2+
    triangleArea (p 3) (p 5) (p 4)<5149/1000 := by
  have paid:=absolute_ends (localSites p) (fun i=>(charge_at p i).trans_le (rods i))
  have fetch (j : Nat) (h : j∈Finset.Icc 1 10) : localSites p (vertex j)=vsub (p j) (p 0):=by rw [localSites,index j h]
  simp only [fetch 1 (by decide),fetch 2 (by decide),fetch 3 (by decide),fetch 4 (by decide),
    fetch 5 (by decide),wedge3] at paid
  change |orient (p 0) (p 1) (p 2)|/2+_+_+_+|orient (p 3) (p 5) (p 4)|/2 < _
  change (|orient (p 0) (p 1) (p 2)|+orient (p 0) (p 2) (p 3)+orient (p 0) (p 3) (p 4)+
    orient (p 0) (p 4) (p 1)+|orient (p 3) (p 5) (p 4)|)/2 < _ at paid
  linarith only [paid]

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}

private theorem reflect_value (b : Bool) (a u v : Point) :
    orient (reflected b a) (reflected b u) (reflected b v)=directed b (orient a u v) := by
  cases b <;> dsimp [reflected,reflect,directed,orient,cross,vsub]; ring

/-- Every witness is taken from the original face. The shared center vertex is translated to zero in the Schur form. -/
theorem five_original (V : Station→Fin n) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (faces : ∀ f : PatchFace,mapped V f∈D.labels.1) (ab : mapped V 1≠mapped V 2)
    (bc : mapped V 2≠mapped V 3) : (∑ f : PatchFace,DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V f))<5149/1000 := by
  let tri:=fun f=>lift3 V (model f)
  choose sign yes using fun f=>sign_exists T (tri f) (faces f)
  have h12 : sign 1=sign 2:=connected_sign T (yes 1) (yes 2) ab (u:=V 3) (z:=V 0)
    (by simp [tri,lift3,model,edges]) (by simp [tri,lift3,model,edges])
  have h23 : sign 2=sign 3:=connected_sign T (yes 2) (yes 3) bc (u:=V 4) (z:=V 0)
    (by simp [tri,lift3,model,edges]) (by simp [tri,lift3,model,edges])
  let b:=sign 2
  choose w disk meets using fun f=>D.face_rods M.covering (faces f)
  let q:=DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q
  let p:=fun i : Nat=>if i<6 then reflected b (DiskCovering.N29.Lower.Classification.OriginalArea.p d (V (i:Station))) else
    reflected b (vsmul (q:ℝ) (w ((i-6:Nat):PatchFace)))
  have lookup : ∀ i : Fin 15,sites.getD i.val 0<6 ∧ (sites.getD i.val 0:Station)∈verts (model (i.val/3:Nat)) ∧
      ¬6+i.val/3<6 ∧ 6+i.val/3-6=i.val/3 := by native_decide
  have rods (i : Fin 15) : sqDist (p (6+i.val/3)) (p (sites.getD i.val 0))≤1:=by
    let f:PatchFace:=(i.val/3:Nat)
    let s:Station:=sites.getD i.val 0
    have atS:s∈verts (model f):=(lookup i).2.1
    have mem:V s∈mapped V f:=by
      simp only [verts,Finset.mem_insert,Finset.mem_singleton] at atS
      rcases atS with eq|eq|eq <;> simp [mapped,lift3,verts,eq]
    have bounds:=(meets f (V s) mem).1
    rw [sqDist_swap] at bounds
    have actual:=mul_le_mul_of_nonneg_left bounds (sq_nonneg (q:ℝ))
    have limit:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2) (sq_nonneg (q:ℝ))).trans
      (by norm_num [q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,Root.cap] : (q:ℝ)^2*(Root.cap:ℝ)^2≤1)
    simpa only [p,ite_eq_right (lookup i).2.2.1,ite_eq_left (lookup i).1,(lookup i).2.2.2,reflected_distance,
      DiskCovering.N29.Lower.Classification.OriginalArea.p,sqDist_vsmul,f,s,q] using (actual.trans limit)
  let v:=fun i : Station=>reflected b (DiskCovering.N29.Lower.Classification.OriginalArea.p d (V i))
  have middle (f : PatchFace) (eq : sign f=b) : value v (model f)=DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V f):=by
    have x:=(yes f).oriented d
    rw [eq] at x
    change orient (reflected b _) (reflected b _) (reflected b _)/2=_
    rw [reflect_value]
    cases side : b <;> simpa [value,directed,tri,lift3,mapped,v,side,neg_div] using x
  have ends (f : PatchFace) : triangleArea (v (model f).1) (v (model f).2.1) (v (model f).2.2)=DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V f):=by
    have area : DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V f)=
        triangleArea (DiskCovering.N29.Lower.Classification.OriginalArea.p d (V (model f).1)) (DiskCovering.N29.Lower.Classification.OriginalArea.p d (V (model f).2.1))
          (DiskCovering.N29.Lower.Classification.OriginalArea.p d (V (model f).2.2)) := DiskCovering.N29.Lower.Classification.OriginalArea.area_three T pos (faces f)
    rw [area]
    change |orient (reflected b _) (reflected b _) (reflected b _)|/2=_
    rw [reflect_value]
    cases b <;> simp [directed,triangleArea,orient]
  have budget:=five p rods
  have middle1:=middle 1 h12;have middle2:=middle 2 rfl;have middle3:=middle 3 h23.symm
  have first:=ends 0;have last:=ends 4
  norm_num [p,model,value,v] at budget first last middle1 middle2 middle3
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V 0)+(DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V 1)+
    (DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V 2)+(DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V 3)+
      (DiskCovering.N29.Lower.Classification.OriginalArea.area T d (mapped V 4)+0))))<5149/1000
  linarith only [budget,first,last,middle1,middle2,middle3]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
