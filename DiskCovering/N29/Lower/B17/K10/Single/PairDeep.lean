module

public import DiskCovering.N29.Lower.B17.K10.Single.PairSelection
meta import DiskCovering.N29.Lower.B17.K10.Single.PairSelection

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (far shellR testR)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.Energy.Schur.Exact.HermitianSchur B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase
open scoped BigOperators Fin.NatCast

def roles (k:Cell) (b:Bool) (a:Rule) :=
  if 24≤a.kind ∧ a.kind≤36 then
  let x:=coreNode (nearLabel b);let y:=coreNode (farLabel b)
  decide (a.equality=false ∧
  (a.kind=24 ∨ a.kind=25 → a.i=ownerNode (a.i.val:Slot10)) ∧
  (a.kind=26 → ∃ j:Slot10,a.i=shellNode j) ∧
  (a.kind=27 → a.i=x ∨ a.i=y) ∧
  (28≤a.kind ∧ a.kind≤34 → a.i=x ∧ a.j=y) ∧
  (35≤a.kind → (a.j=x ∨ a.j=y) ∧ a.j∈verts (named k a.f) ∧
    (a.kind=35 → a.i∈verts (named k a.f)) ∧ (a.kind=36 → a.i=faceNode a.f) ∧
    a.cap=((if a.kind=35 then 2 else 1)+(if a.j=x then 43/50 else shellR))^2))
  else true

theorem bindings : books.all (fun s=>s.laws.all (roles s.key s.swap) && s.leaves.all (fun v=>v.extra.all (roles s.key s.swap)))=true:=by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem length_to_face (W:Drawn C) (f:Face) (i:Node) (mem:i∈verts (named C.key f)) :
    length (vsub (W.V (faceNode f)) (W.V i))≤1:=
  (sq_le_sq₀ (length_nonneg _) zero_le_one).mp (by
    rw [length_sq,one_pow]
    simpa only [sqNorm,vsub,sqDist] using (W.legs f i mem).1)
theorem pair_leg (W:Drawn C) (f:Face) (i j:Node) (hi:i∈verts (named C.key f)) (hj:j∈verts (named C.key f)) :
    length (vsub (W.V i) (W.V j))≤2:=by
  have a:=length_to_face W f i hi;have b:=length_to_face W f j hj
  have tr:=length_vsub_triangle (W.V i) (W.V (faceNode f)) (W.V j)
  rw [length_vsub_swap (W.V i) (W.V (faceNode f))] at tr
  linarith only [tr,a,b]

theorem ar_radii (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (j:Slot10) :
    ((q:ℝ)-1≤length (W.V (ownerNode j)) ∧ length (W.V (ownerNode j))≤441631/100000) ∧
      (shellR:ℝ)≤length (W.V (shellNode j)):=by
  let o:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
  have own : o∈positiveOwners d:=by
    unfold o Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner;rw [owner_at_pose]
    exact (Residual.Bridge.Receiver.BridgeLeaf.rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have non:0≤(q:ℝ):=by norm_num [q]
  have qr:(q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap non).trans (by norm_num [q,Root.cap])
  have eq : length (W.V (ownerNode j))=length (scaled d o):=by
    rw [W.raw _ (lt_trans (node_index.1 j).1 (by decide)),reflected_length,(original_sites C).1]
    have scale : B17Unit22.DeepCircle.Q=(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
    simp only [rho,scaled,scale,o]
  have low :(q:ℝ)-1≤length (W.V (ownerNode j)):=by
    rw [eq,scaled,length_vsmul_nonneg _ _ non];exact (DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at non M qr own).1
  have high:length (scaled d o)≤441631/100000:=by
    change length (vsmul (q:ℝ) (d o))≤_
    rw [length_vsmul_nonneg _ _ non]
    have wall:=mul_le_mul_of_nonneg_left (M.radial_wall o) (sq_nonneg (q:ℝ))
    rw [←length_sq] at wall
    have k:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/49) coarse 2
    norm_num [q] at wall ⊢;nlinarith only [wall,k,length_nonneg (d o)]
  have ends : ownerNode j∈verts (named C.key (faceSide j)) ∧ shellNode j∈verts (named C.key (faceSide j)):=by
    have ix:=node_index.2.2.2.2.2.1 j;simp [named,ix,verts]
  have l:=pair_leg W (faceSide j) _ _ ends.1 ends.2
  have tri:=length_vsub_triangle (W.V (ownerNode j)) (W.V (shellNode j)) (0,0)
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at tri
  exact ⟨⟨low,eq ▸ high⟩,by simpa only [shellR,Rat.cast_sub,Rat.cast_ofNat] using (show (q:ℝ)-3≤length (W.V (shellNode j)) by linarith only [tri,l,low])⟩

theorem deep_geometry (W:Drawn C) :
    let x:=near W;let y:=far W
    length x≤length y ∧ length x<43/50 ∧ length y<(shellR:ℝ) ∧ length (vsub x y)≤2 ∧
    (shellR:ℝ)*sqNorm x+(eccentricity:ℝ)*sqNorm y≤2*(shellR:ℝ)*(eccentricity:ℝ) ∧
    sqNorm x+sqNorm y≤(shellR:ℝ)^2+(eccentricity:ℝ)^2 ∧ sqNorm x≤1-(testR:ℝ)^2 ∧
    sqNorm x-(testR:ℝ)*cross x y≤1-(testR:ℝ)^2 ∧ sqNorm x+(testR:ℝ)*cross x y≤1-(testR:ℝ)^2:=by
  let X:=scaled d (sites C (nearLabel W.swap));let Y:=scaled d (sites C (farLabel W.swap))
  obtain ⟨ell,sum,_,up,lo,_⟩:=W.compact
  have xx : near W=reflected W.direction X:=deep_nodes W _
  have yy : far W=reflected W.direction Y:=deep_nodes W _
  rw [xx,yy]
  have norm (z:Point) : sqNorm (reflected W.direction z)=length z^2:=by rw [←length_sq,reflected_length]
  simp only [reflected_length,reflected_length_sub,norm]
  refine ⟨W.near_far.1,W.near_far.2.2.1,W.far_radius,W.leg,ell,sum,by linarith only [up,lo],?_⟩
  cases flag:W.direction <;> simp only [reflected,Bool.false_eq_true,ite_false,ite_true,reflect_cross]
  · exact ⟨lo,up⟩
  · constructor <;> dsimp only [X,Y] <;> nlinarith only [up,lo]

theorem deep_price (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (a:Rule) (scope:roles C.key W.swap a=true) (degree:24≤a.kind ∧ a.kind≤36) : a.holds C.key W.V:=by
  unfold roles at scope
  rw [ite_eq_left degree] at scope
  obtain ⟨no,owner,shell,core,xy,inc⟩:=of_decide_eq_true scope
  obtain ⟨ord,rad,farR,leg,ell,sum,nearQ,lo,hi⟩:=deep_geometry W
  have sqU {z:Point} {c:ℝ} (h:length z≤c) : sqNorm z≤c^2:=by rw [←length_sq];exact pow_le_pow_left₀ (length_nonneg _) h 2
  have sqL {z:Point} {c:ℝ} (c0:0≤c) (h:c≤length z) : c^2≤sqNorm z:=by rw [←length_sq];exact pow_le_pow_left₀ c0 h 2
  by_cases r0:a.kind<28
  · have tags : a.kind=24 ∨ a.kind=25 ∨ a.kind=26 ∨ a.kind=27:=by omega
    rcases tags with h|h|h|h
    · let j:Slot10:=a.i.val
      have paid := sqL (by norm_num [q]:0≤(q:ℝ)-1) (ar_radii W M coarse cap j).1.1
      simp [Rule.holds,h,Rule.terms,Rule.cost,no,eval_times,norm_value]
      rw [owner (Or.inl h)]
      exact paid
    · let j:Slot10:=a.i.val
      simp [Rule.holds,h,Rule.terms,Rule.cost,no,norm_value]
      rw [owner (Or.inr h)]
      exact sqU (ar_radii W M coarse cap j).1.2
    · obtain ⟨j,hj⟩:=shell h
      simpa [Rule.holds,h,Rule.terms,Rule.cost,no,hj,eval_times,norm_value] using neg_le_neg (sqL (by norm_num [shellR,q]) (ar_radii W M coarse cap j).2)
    · rcases core h with left|right
      · simpa [Rule.holds,h,Rule.terms,Rule.cost,no,left,norm_value,near] using sqU (ord.trans farR.le)
      · simpa [Rule.holds,h,Rule.terms,Rule.cost,no,right,norm_value,far] using sqU farR.le
  · by_cases r1:a.kind≤34
    · obtain ⟨x,y⟩:=xy ⟨by omega,r1⟩
      have same : sqNorm (near W)≤sqNorm (far W):=by simpa only [length_sq] using (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mpr ord
      have c : sqDist (near W) (far W)≤4:=by
        have h:=sqU leg;change sqDist (near W) (far W)≤(2:ℝ)^2 at h;norm_num at h;exact h
      have tags : a.kind=28 ∨ a.kind=29 ∨ a.kind=30 ∨ a.kind=31 ∨ a.kind=32 ∨ a.kind=33 ∨ a.kind=34:=by omega
      rcases tags with h|h|h|h|h|h|h
      all_goals simp [Rule.holds,h,Rule.terms,Rule.cost,no,x,y,eval_add,eval_times,norm_value,rod_value,im,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
      · simpa [near,testR] using nearQ
      · exact same
      · simpa [near,far,shellR,eccentricity] using ell
      · simpa [near,far,shellR,eccentricity] using sum
      · exact c
      · simp only [near,far,testR,Rat.cast_sub,Rat.cast_ofNat] at lo
        nlinarith only [lo]
      · simpa [near,far,testR] using hi
    · obtain ⟨which,mem,site,witness,cost⟩:=inc (by omega)
      let z:=W.V a.j
      let u:ℚ:=if a.j=coreNode (nearLabel W.swap) then 43/50 else shellR
      have sized : length z≤(u:ℝ):=by
        rcases which with x|y
        · simpa [u,x,z,near] using rad.le
        · have ne : coreNode (farLabel W.swap)≠coreNode (nearLabel W.swap):=by cases h:W.swap <;> decide
          simpa [z,u,y,ne,far] using farR.le
      have tags : a.kind=35 ∨ a.kind=36:=by omega
      rcases tags with h|h
      · have l:=pair_leg W a.f a.i a.j (site h) mem
        have tr:=length_vsub_triangle (W.V a.i) z (0,0);rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at tr
        have paid:=sqU (show length (W.V a.i)≤2+(u:ℝ) by linarith only [l,tr,sized])
        simpa [Rule.holds,Rule.terms,Rule.cost,h,no,cost,norm_value,u] using paid
      · have l:=length_to_face W a.f a.j mem
        have tr:=length_vsub_triangle (W.V (faceNode a.f)) z (0,0);rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at tr
        have paid:=sqU (show length (W.V (faceNode a.f))≤1+(u:ℝ) by linarith only [l,tr,sized])
        simpa [Rule.holds,Rule.terms,Rule.cost,h,no,cost,norm_value,witness h,u] using paid
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
