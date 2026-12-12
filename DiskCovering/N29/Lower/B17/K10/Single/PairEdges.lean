module

public import DiskCovering.N29.Lower.B17.K10.Single.RatioInvoice
public import DiskCovering.N29.Lower.B17.K10.Single.ChordExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner far)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.Energy.Schur.Exact.HermitianSchur Geometry.Basic.OrthogonalPhase B17Unit22.SecondFrontier
open scoped BigOperators Fin.NatCast

def rotate3 (a b c:Node):List (Trio Node):=[(a,b,c),(b,c,a),(c,a,b)]
def seamFace (k:Cell) (x y z:Node):Face:=((List.finRange 22).find? (fun f=>
     decide (x∈verts (named k f) ∧ y∈verts (named k f) ∧ z∈verts (named k f)))).getD 0
def orientedFace (k:Cell) (f:Face) (x y z:Node):Bool:=
    let plus:=directedSeam k f x z=1
    decide (x∈verts (named k f) ∧ y∈verts (named k f) ∧ z∈verts (named k f) ∧
    (if plus then named k f∈rotate3 x y z else named k f∈rotate3 y x z))
def edgeScope (a:Rule) (s:Book) (v:Leaf):Bool:=decide (46≤a.kind ∧ a.kind≤51 →
  let x:=coreNode (nearLabel s.swap);let y:=coreNode (farLabel s.swap)
  let f:=seamFace s.key x y a.i;let g:=seamFace s.key x y a.j
  let h:Fin 5:=a.j.val;let j:Slot10:=a.i.val;let k:=j+((Arc.step h).val:Slot10)
  a.equality=false ∧ (a.kind=46→a.i=x ∧ a.j=y ∧ -(priceL s.key)^2≤a.cost) ∧
  (a.kind=47→ orientedFace s.key f x y a.i=true ∧ orientedFace s.key g x y a.j=true ∧
       directedSeam s.key f x a.i= -directedSeam s.key g x a.j ∧
       (2*(286/100:ℚ)^2≤a.cost ∨ (10≤a.cost ∧ 0≤v.window.b ∧ v.window.b*v.radius^2≤1/2))) ∧
  (a.kind=48→a.i=x ∧ (if x=coreNode 10 then coreNode 11 else coreNode 10)=y ∧ orientedFace s.key a.f x y a.j=true ∧
       0≤slope s.key ∧ 0<priceL s.key ∧ 1≤(1/4+(slope s.key)^2)*(priceL s.key)^2 ∧ 0≤a.cost) ∧
  (49≤a.kind→ directFace s.key j (chief s.key j)) ∧ (a.kind=49 ∨ a.kind=50→0≤a.cost) ∧
  (a.kind=51→ directFace s.key k (chief s.key k) ∧ (q-2)^2*(Arc.bank.get h).intercept≤a.cost))

open scoped Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {R:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m R}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d R}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem true_chord (W:Drawn C) (M:CappedMinimum 29 n R d) (A:Autonomous d m R D.labels S)
    (hn:n=29) (coarse:10/49≤R) (cap:R≤(Root.cap:ℝ)) (inner:Inner D S)
    (one:(origins D hb).card=1) (lo:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7) (many:5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key):
    0<sqDist (near W) (far W) ∧ ((priceL C.key:ℚ):ℝ)^2≤sqDist (near W) (far W):=by
  have base:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.required_length C A M hn coarse cap inner one lo hi many
  have radius : (priceL C.key:ℝ)<length (vsub (near W) (far W)):=by
    rw [near,far,deep_nodes,deep_nodes]
    have reflect (a b:Point):length (vsub (reflected W.direction a) (reflected W.direction b))=length (vsub a b):=by
      cases W.direction <;> simp [reflected,reflect,length,sqNorm,vsub]; congr 1; ring
    rw [reflect]
    change (priceL C.key:ℝ)<length (vsub _ _)
    change (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.required C.key:ℝ)<_
    cases W.swap
    · simpa only [nearLabel,farLabel,Bool.false_eq_true,ite_false] using base
    · simp only [nearLabel,farLabel,ite_true]
      rwa [length_vsub_swap]
  have positive : (0:ℝ)<(priceL C.key:ℝ):=by dsimp [priceL];split_ifs <;> norm_num
  have z:=(sq_lt_sq₀ positive.le (length_nonneg _)).mpr radius
  rw [length_sq] at z;exact ⟨(sq_pos_of_pos positive).trans z,z.le⟩

structure OriginalFace (W:Drawn C) (f:Face) (x y z:Node) : Prop where
  sign : let s:=(directedSeam C.key f x z:ℝ);s^2=1 ∧ 0≤s*orient (W.V x) (W.V y) (W.V z)
  members : x∈verts (named C.key f) ∧ y∈verts (named C.key f) ∧ z∈verts (named C.key f)
  eq1 : sqDist (W.V (faceNode f)) (W.V x)=sqDist (W.V (faceNode f)) (W.V y)
  eq2 : sqDist (W.V (faceNode f)) (W.V x)=sqDist (W.V (faceNode f)) (W.V z)
  cap : sqDist (W.V (faceNode f)) (W.V x)≤1

theorem original_seam (W:Drawn C) (f:Face) (x y z:Node) (cert:orientedFace C.key f x y z=true) :
    OriginalFace W f x y z:=by
  obtain ⟨hx,hy,hz,signed⟩:=of_decide_eq_true cert
  refine ⟨?_,⟨hx,hy,hz⟩,Seam.in_pair W _ _ _ hx hy,Seam.in_pair W _ _ _ hx hz,(W.legs f x hx).1⟩
  have pos:=Seam.positive W f;change 0<value W.V _ at pos
  by_cases s:directedSeam C.key f x z=1
  · rw [ite_eq_left s] at signed;rw [s];norm_num
    simp only [rotate3,List.mem_cons,List.not_mem_nil,or_false] at signed
    rcases signed with h|h|h <;> rw [h] at pos <;> dsimp [value,orient,cross,vsub] at pos ⊢ <;> linarith only [pos]
  · have negative:directedSeam C.key f x z= -1:=by unfold directedSeam at s ⊢; split_ifs at * <;> norm_num at *
    rw [ite_eq_right s] at signed;rw [negative];norm_num
    simp only [rotate3,List.mem_cons,List.not_mem_nil,or_false] at signed
    rcases signed with h|h|h <;> rw [h] at pos <;> dsimp [value,orient,cross,vsub] at pos ⊢ <;> linarith only [pos]

theorem end_cost (W:Drawn C) (f:Face) (i:Node) (z:OriginalFace W f (coreNode (nearLabel W.swap)) (coreNode (farLabel W.swap)) i):
    sqNorm (W.V i)≤(286/100:ℝ)^2:=by
  have le:=pair_leg W f i _ z.members.2.2 z.members.1
  have tr := length_vsub_triangle (W.V i) (near W) (0,0)
  have zero (a : Point) : vsub a (0,0) = a := by
    apply Prod.ext <;> simp [vsub]
  rw [zero,zero] at tr
  have rad: length (near W)<43/50:=(deep_geometry W).2.1
  have h:length (W.V i)≤286/100:=by change length (vsub (W.V i) (near W))≤2 at le;linarith only [tr,rad,le]
  rw [←length_sq];exact pow_le_pow_left₀ (length_nonneg _) h 2

theorem endpoint_pair (W:Drawn C) (v:Leaf) (inner:Inner D S) (ok:radiusGood v=true) (box:v.window.contains (boxPoint W))
    (chord:0<sqDist (near W) (far W)) (a b:Node) (f g:Face)
    (u:OriginalFace W f (coreNode (nearLabel W.swap)) (coreNode (farLabel W.swap)) a)
    (w:OriginalFace W g (coreNode (nearLabel W.swap)) (coreNode (farLabel W.swap)) b)
    (op:directedSeam C.key f (coreNode (nearLabel W.swap)) a= -directedSeam C.key g (coreNode (nearLabel W.swap)) b)
    (l:0≤v.window.b) (t:v.window.b*v.radius^2≤1/2) :
    sqNorm (W.V a)+sqNorm (W.V b)≤10:=by
  have yp:0<sqNorm (far W):=by rw [←length_sq];exact sq_pos_of_pos (by simpa only [far,deep_nodes,reflected_length] using W.sector.1)
  have re:= (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.moments (X:=near W) yp).1
  have norm: sqNorm (far W)≤(v.radius:ℝ)^2:=by
    rw [←length_sq];exact pow_le_pow_left₀ (length_nonneg _) (radius_bound W inner v ok box) 2
  have length:=mul_le_mul_of_nonneg_right box.2.1 yp.le
  have r:=mul_le_mul_of_nonneg_left norm (by exact_mod_cast l : 0≤(v.window.b:ℝ))
  have maximum : dot (near W) (far W)≤1/2:=by
    change (boxPoint W).1*sqNorm (far W)≤_ at length
    change dot (near W) (far W)=(boxPoint W).1*sqNorm (far W) at re
    have t' := (Rat.cast_le (K := ℝ)).mpr t
    have bound : (v.window.b:ℝ)*(v.radius:ℝ)^2≤1/2 := by
      simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using t'
    exact re.le.trans (length.trans (r.trans bound))
  let s:=(directedSeam C.key f (coreNode (nearLabel W.swap)) a:ℝ)
  have gsign:(directedSeam C.key g (coreNode (nearLabel W.swap)) b:ℝ)= -s:=by
    have swap : directedSeam C.key g (coreNode (nearLabel W.swap)) b = -directedSeam C.key f (coreNode (nearLabel W.swap)) a := by linarith only [op]
    dsimp [s];exact_mod_cast swap
  have a1:=u.sign.2;have b1:=w.sign.2
  change 0≤s*orient (near W) (far W) (W.V a) at a1
  rw [gsign] at b1
  change 0≤(-s)*orient (near W) (far W) (W.V b) at b1
  have split:s=1 ∨ s= -1:=by
    dsimp [s,directedSeam];split_ifs <;> norm_num
  rcases split with h|h
  · rw [h] at a1 b1
    exact Seam.opposed chord maximum (by simpa using a1) (by simpa [neg_nonneg] using b1) u.eq1 u.eq2 u.cap w.eq1 w.eq2 w.cap
  · rw [h] at a1 b1
    rw [add_comm];exact Seam.opposed chord maximum (by simpa using b1) (by simpa [neg_nonneg] using a1) w.eq1 w.eq2 w.cap u.eq1 u.eq2 u.cap
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
