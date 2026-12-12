module

public import DiskCovering.N29.Lower.B17.K10.Single.Sharp
public import DiskCovering.N29.Lower.B17.K10.Single.PairMoment
public import DiskCovering.N29.Lower.B17.K10.Single.OwnerArea
public import DiskCovering.N29.Lower.B17.K10.Single.Gamma
public import DiskCovering.N29.Lower.B17.K10.Single.Arc

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.Energy.Schur.Exact.HermitianSchur B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open Geometry.Basic.OrthogonalPhase B17Unit22.SecondFrontier DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast

def surface (r:Rule) (k:Cell):Bool:=decide (37≤r.kind ∧ r.kind≤45 → r.equality=false ∧
    (r.kind=37→((active k).length:ℚ)*(q+1)^2≤r.cost) ∧
    (r.kind=38→-(653/5:ℚ)≤r.cost) ∧ (r.kind=39→0≤r.cost) ∧
    (r.kind=40→10*Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi-268416/10000≤r.cost) ∧
    (r.kind=41→-(268416/10000:ℚ)≤r.cost) ∧ (r.kind=42→12*Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi≤r.cost) ∧
    (r.kind=43→10*Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi≤r.cost) ∧
    (r.kind=44→let b:=decide (r.j.val=1);-gammaFloor b+10*eta b*Gamma.roof.get (r.i.val:Gamma.Mode)≤r.cost) ∧
    (r.kind=45→((star k r.i (decide (r.j.val=1))).length:ℚ)*Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi≤r.cost))

noncomputable section
variable {n:Nat} {d:Fin n→Point} {R:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m R}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d R}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}
theorem eval_list {ι:Type} (V:Node→Point) (f:ι→Polynomial) (l:List ι):
    eval V (l.flatMap f)=(l.map (fun i=>eval V (f i))).sum:=by
  induction l with
  | nil=>rfl
  | cons x xs ih=>simp only [List.flatMap_cons,List.map_cons,List.sum_cons,eval_add,ih]
theorem sum_len {ι:Type} (l:List ι) (f:ι→ℝ) (p:ℝ) (cap:∀i∈l,f i≤p) :
    (l.map f).sum≤(l.length:ℝ)*p:=by
  induction l with
  | nil=>simp
  | cons i l ih=>
    have h:=cap i List.mem_cons_self
    have b:=ih (fun a m=>cap a (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h,b]

theorem original_rows (W:Drawn C) :
    eval W.V (allCore C.key)=∑ f:Core,area W.T d (verts (central C f)) ∧
    eval W.V (allSide C.key)=Gamma.sideSum C W.T ∧
    eval W.V shellEdges=Gamma.rodSum C:=by
  have cent (i:Core):(originalFace C (faceCore i)).val=verts (central C i):=by
    obtain ⟨a,b⟩:=node_index.2.2.2.2.1 i;simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,a,b,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.coreFace]
  have side' (i:Slot10):(originalFace C (faceSide i)).val=Gamma.sides C i:=by
    obtain ⟨a,b⟩:=node_index.2.2.2.2.2.1 i;simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,a,b,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.outsideFace,Gamma.sides]
  have sh (j:Slot10):W.V (shellNode j)=reflected W.direction (p d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint C j)):=by
    change W.V (coreNode (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j))=_;rw [deep_nodes];rfl
  constructor
  · rw [allCore,eval_list,←List.ofFn_eq_map,List.sum_ofFn];simp only [det_value,W.area,cent]
  constructor
  · rw [allSide,eval_list,←List.ofFn_eq_map,List.sum_ofFn];simp only [det_value,W.area,side',Gamma.sideSum]
  · rw [shellEdges,eval_list,←List.ofFn_eq_map,List.sum_ofFn]
    apply Finset.sum_congr rfl;intro j _
    rw [rod_value,sh,sh]
    cases W.direction
    · rfl
    · simp [reflected,reflect,sqDist];ring

theorem active_cap (W:Drawn C) (M:CappedMinimum 29 n R d) (i:Node) (mem:i∈active C.key) :
    sqNorm (W.V i)≤((q+1:ℚ):ℝ)^2:=by
  have raw (u:Node) (h:u.val<22):length (W.V u)≤(q:ℝ):=by
    rw [W.raw u h,reflected_length]
    have eq : B17Unit22.DeepCircle.Q=(q:ℝ) := by norm_num [B17Unit22.DeepCircle.Q,q]
    rw [rho,eq]
    rw [length_vsmul_nonneg _ _ (by norm_num [q])]
    have wall:=M.radial_wall (label C u)
    have unit:length (d (label C u))≤1:=by
      apply (sq_le_sq₀ (length_nonneg _) zero_le_one).mp
      rw [length_sq];nlinarith only [wall,sq_nonneg R]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left unit (show (0:ℝ)≤q by norm_num [q])
  have h:length (W.V i)≤((q+1:ℚ):ℝ):=by
    by_cases r0:i.val<22
    · exact (raw _ r0).trans (by push_cast;linarith)
    by_cases r1:i.val<44
    · let f:Face:=((i.val-22:Nat):Face)
      have z:faceNode f=i:=Fin.ext (by dsimp [faceNode,f];omega)
      let j:=(named C.key f).1
      have hit:j∈verts (named C.key f):=by simp [j,verts]
      have len:=length_to_face W f j hit
      have tri:=length_vsub_triangle (W.V (faceNode f)) (W.V j) (0,0)
      have zero (v : Point) : vsub v (0,0)=v := by simp [vsub]
      rw [zero,zero] at tri
      have small:=raw j (node_index.2.2.2.2.2.2 C.key f j hit)
      rw [←z];push_cast;linarith only [tri,len,small]
    · have scope:=of_decide_eq_true (List.mem_filter.mp mem).2
      obtain ⟨f,real⟩:=scope.resolve_left r1
      let j:Slot10:=((i.val-44:Nat):Slot10)
      have index:crossNode j=i:=Fin.ext (by dsimp [crossNode,j];omega)
      rw [←index,(W.crosses j f real).1];norm_num [q,B17Unit22.SecondFrontier.boundary,B17Unit22.DeepCircle.Q]
  rw [←length_sq];exact pow_le_pow_left₀ (length_nonneg _) h 2

theorem surface_price (W:Drawn C) (M:CappedMinimum 29 n R d) (A:Autonomous d m R D.labels S)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤R) (cap:R≤(Root.cap:ℝ))
    (one:(origins D hb).card=1) (a:Rule) (check:surface a C.key=true) (tags:37≤a.kind ∧ a.kind≤45) :
    a.holds C.key W.V:=by
  unfold surface at check
  obtain ⟨ne,p37,p38,p39,p40,p41,p42,p43,p44,p45⟩:=(of_decide_eq_true check) tags
  rw [Rule.holds,ne,ite_eq_right (by decide : ¬false=true)]
  obtain ⟨cd,sd,rd⟩:=original_rows W
  have hi (f:Face):eval W.V (det (named C.key f))≤(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ):=by
    rw [det_value,W.area];exact Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.area_cap C M cap W.T (originalFace C f).property
  have core:eval W.V (allCore C.key)≤12*(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ):=by
    rw [allCore,eval_list];simpa only [List.length_finRange,Nat.cast_ofNat] using sum_len (List.finRange 12) _ _ (fun j _=>hi (faceCore j))
  have side':eval W.V (allSide C.key)≤10*(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ):=by
    rw [allSide,eval_list];simpa only [List.length_finRange,Nat.cast_ofNat] using sum_len (List.finRange 10) _ _ (fun j _=>hi (faceSide j))
  have total:eval W.V (allCore C.key)+eval W.V (allSide C.key)=∑ f∈innerRows D,area W.T d f:=by
    rw [cd,sd];exact cover_all C M A hn coarse cap W.T
  have floor:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp.lower_area D M A C.patch hb hn coarse cap W.T W.positive one
  have h:a.kind=37 ∨ a.kind=38 ∨ a.kind=39 ∨ a.kind=40 ∨ a.kind=41 ∨ a.kind=42 ∨ a.kind=43 ∨ a.kind=44 ∨ a.kind=45:=by omega
  rcases h with h|h|h|h|h|h|h|h|h
  · simp only [Rule.terms,h,eval_list,norm_value]
    have bounds := (Rat.cast_le (K:=ℝ)).mpr (p37 h)
    simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Rat.cast_pow] at bounds
    have normBound := sum_len _ _ _ (active_cap W M)
    rw [Rat.cast_add,Rat.cast_one] at normBound
    exact normBound.trans bounds
  · have mom:=radial_moment W M A hn full coarse cap
    simp only [Rule.terms,h,eval_times,providerNorm,eval_list,←List.ofFn_eq_map,List.sum_ofFn,norm_value,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    have fee : -(653/5:ℝ)≤(a.cost:ℝ) := by
      simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr (p38 h)
    exact (neg_le_neg mom).trans fee
  · have ring:=owner_area W M coarse cap
    have mid:eval W.V providerRing=(1/2:ℝ)*∑ j:Slot10,cross (W.V (ownerNode j)) (W.V (ownerNode (j+1))):=by
      rw [providerRing,eval_list,←List.ofFn_eq_map,List.sum_ofFn,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j _;simp [eval_times,im,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
    simp only [Rule.terms,h,eval_times,mid,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    have fee : (0:ℝ)≤(a.cost:ℝ) := by
      simpa only [Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr (p39 h)
    linarith only [ring,fee]
  · simp only [Rule.terms,h,eval_times,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    have roof:(10:ℝ)*(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ)-268416/10000≤(a.cost:ℝ):=by
      simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr (p40 h)
    linarith only [total,side',floor,roof]
  · simp only [Rule.terms,h,eval_times,eval_add,Rat.cast_neg,Rat.cast_one,neg_one_mul,total]
    have fee : -(268416/10000:ℝ)≤(a.cost:ℝ) := by
      simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr (p41 h)
    exact (neg_le_neg floor.le).trans fee
  · simpa only [Rule.terms,h] using core.trans (by exact_mod_cast p42 h : 12*(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ)≤(a.cost:ℝ))
  · simpa only [Rule.terms,h] using side'.trans (by exact_mod_cast p43 h : 10*(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ)≤(a.cost:ℝ))
  · let i:Gamma.Mode:=(a.i.val:Gamma.Mode);let b:=decide (a.j.val=1)
    have inequality:=Gamma.mixed C M A hn coarse cap W.T W.positive one i b
    have quote:-(gammaFloor b:ℝ)+10*(eta b:ℝ)*(Gamma.roof.get i:ℝ)≤(a.cost:ℝ):=by exact_mod_cast p44 h
    have result:=inequality.trans quote
    simp only [Rule.terms,h,eval_add,eval_times,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    rw [total,sd,rd]
    exact result
  · simp only [Rule.terms,h,eval_list]
    have bounds := (Rat.cast_le (K:=ℝ)).mpr (p45 h)
    simp only [Rat.cast_mul,Rat.cast_natCast] at bounds
    exact (sum_len _ _ _ (fun j _=>hi j)).trans bounds
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
