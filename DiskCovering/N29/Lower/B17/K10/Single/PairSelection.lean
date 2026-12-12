module

public import DiskCovering.N29.Lower.B17.K10.Single.PairBank
meta import DiskCovering.N29.Lower.B17.K10.Single.PairBank

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length_sq sqDist_eq sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.Energy.Schur.Exact.HermitianSchur B17Unit22.SecondFrontier
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : Nat} {centers : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram centers m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners centers).card=17} {cover : covers n centers r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem rod_value (V : Node→Point) (a b : Node):eval V (rod a b)=sqDist (V a) (V b):=by simp [rod,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
theorem norm_value (V : Node→Point) (a : Node):eval V (norm a)=sqNorm (V a):=by simp [norm,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
theorem re_value (V : Node→Point) (a b : Node):eval V (re a b)=dot (V a) (V b):=by
  simp [re,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist_eq]; ring
theorem det_value (V : Node→Point) (t : Trio Node):eval V (det t)=value V t:=by
  simp [det,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,value,orient,cross,vsub]; ring

theorem auto_price (W : Drawn C) (M:CappedMinimum 29 n r centers) (cap:r≤(Root.cap:ℝ))
    (a : Rule) (ok:a.valid C.key=true) (kind:1≤a.kind ∧ a.kind≤10) : a.holds C.key W.V:=by
  obtain ⟨plain,eqs,anchors⟩:=of_decide_eq_true ok
  let t:=named C.key a.f
  have first:=W.legs a.f t.1 (by simp [t,verts])
  have second:=W.legs a.f t.2.1 (by simp [t,verts])
  have third:=W.legs a.f t.2.2 (by simp [t,verts])
  by_cases lo:a.kind<5
  · have cases_ : a.kind=1 ∨ a.kind=2 ∨ a.kind=3 ∨ a.kind=4:=by omega
    rcases cases_ with tag|tag|tag|tag
    · have e:=plain (Or.inl tag)
      simp only [Rule.holds,Rule.terms,Rule.cost,tag,e,Bool.false_eq_true,ite_false,probes,eval_add,rod_value]
      change sqDist _ (W.V t.1)+sqDist _ (W.V t.2.1)+sqDist _ (W.V t.2.2)≤3
      linarith only [first.1,second.1,third.1]
    · obtain ⟨ai,aj,e⟩:=eqs tag
      have li:=W.legs a.f a.i ai;have lj:=W.legs a.f a.j aj
      have i:=node_index.2.2.2.2.2.2 C.key a.f a.i ai
      have j:=node_index.2.2.2.2.2.2 C.key a.f a.j aj
      simp [Rule.holds,Rule.terms,Rule.cost,tag,e,eval_add,eval_times,rod_value,le_antisymm (li.2 _ j) (lj.2 _ i)]
    · have e:=plain (Or.inr (Or.inl tag))
      simpa [Rule.holds,Rule.terms,Rule.cost,tag,e,det_value,W.area] using
        (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.area_cap C M cap W.T (originalFace C a.f).property)
    · have e:=plain (Or.inr (Or.inr tag))
      have positive:=W.positive (originalFace C a.f)
      have ar : 0≤DiskCovering.N29.Lower.Classification.OriginalArea.area W.T centers (originalFace C a.f).val:=by
        rw [DiskCovering.N29.Lower.Classification.OriginalArea.area,dite_eq_left (originalFace C a.f).property]
        change 0≤orient (DiskCovering.N29.Lower.Classification.OriginalArea.p centers _) (DiskCovering.N29.Lower.Classification.OriginalArea.p centers _) (DiskCovering.N29.Lower.Classification.OriginalArea.p centers _)/2
        simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient]
        apply div_nonneg (mul_nonneg (sq_nonneg _) positive.le) (by norm_num)
      simpa [Rule.holds,Rule.terms,Rule.cost,tag,e,eval_times,det_value,W.area] using neg_nonpos_of_nonneg ar
  · have range : 5≤a.kind ∧ a.kind≤10:=⟨by omega,kind.2⟩
    obtain ⟨src,deep,other,eq⟩:=anchors range
    let j : Slot10:=a.i.val
    let f : Core:=a.f.val
    have h:=W.crosses j f ⟨src,deep⟩
    obtain ⟨rad,tan,match_,one,nearest,_⟩:=h
    have normed : sqNorm (W.V (crossNode j))=((q:ℝ)-2)^2:=by
      rw [←length_sq,rad];norm_num [B17Unit22.SecondFrontier.boundary,B17Unit22.DeepCircle.Q,q]
    have out : ((q:ℝ)-2)^2≤sqNorm (W.V (faceNode (faceSide j))):=by
      have z : 0≤sqDist (W.V (crossNode j)) (W.V (faceNode (faceSide j))):=by dsimp [sqDist];positivity
      rw [sqDist_eq] at z
      linarith only [z,normed,tan]
    have cases_ : a.kind=5 ∨ a.kind=6 ∨ a.kind=7 ∨ a.kind=8 ∨ a.kind=9 ∨ a.kind=10:=by omega
    rcases cases_ with tag|tag|tag|tag|tag|tag
    all_goals simp only [tag] at eq
    all_goals norm_num at eq
    all_goals simp [Rule.holds,Rule.terms,Rule.cost,tag,eq,eval_add,eval_times,rod_value,norm_value,re_value]
    · exact le_trans (add_le_add one (match_ ▸ one)) (by norm_num)
    · linarith only [match_]
    · exact normed
    · exact out
    · exact normed.ge.trans tan
    · exact nearest a.j (other tag)
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (ratio)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg length_sq sqNorm)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical

def root : Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box:=⟨-1,1,-1,1⟩
def rectangle : Nat→Nat→Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box
  | 0,_=>root
  | n+1,c=>if c≤1 then root else Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split (rectangle n (c/2)) (decide (c%2=1))
def Leaf.window (v:Leaf):=rectangle 20 v.path
def tree (s:Book) (fuel code:Nat) (z:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box) : Bool:=
  if s.leaves.any (fun v=>decide (v.path=code ∧ v.window=z)) then true else
  match fuel with
  | 0=>false
  | k+1=>tree s k (2*code) (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split z false) && tree s k (2*code+1) (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split z true)
def Tagged (s:Book) (code:Nat) (P:Point) (z:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box) (fuel:Nat):Prop:=
  ∃ v∈s.leaves, ∃ box:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box,box.contains P ∧
    ∃ steps:List Bool,steps.length≤fuel ∧
      steps.foldl (fun k:Nat=>fun b=>2*k+if b then 1 else 0) code=v.path ∧ steps.foldl Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split z=box ∧ box=v.window

theorem coverage_tree : books.all (fun s=>tree s 20 1 root)=true:=by native_decide

theorem choose (s:Book) (n code:Nat) (z:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box) (P:Point) (actual:z.contains P)
    (ok:tree s n code z=true) : Tagged s code P z n:=by
  induction n generalizing code z with
  | zero=>
    have someLeaf:s.leaves.any (fun v=>decide (v.path=code ∧ v.window=z))=true:=by simpa [tree] using ok
    obtain ⟨v,m,eq⟩:=List.any_eq_true.mp someLeaf
    exact ⟨v,m,z,actual,[],by simp,(of_decide_eq_true eq).1.symm,rfl,(of_decide_eq_true eq).2.symm⟩
  | succ n ih=>
    by_cases someLeaf:s.leaves.any (fun v=>decide (v.path=code ∧ v.window=z))=true
    · obtain ⟨v,m,eq⟩:=List.any_eq_true.mp someLeaf
      exact ⟨v,m,z,actual,[],by simp,(of_decide_eq_true eq).1.symm,rfl,(of_decide_eq_true eq).2.symm⟩
    · rw [tree,ite_eq_right someLeaf] at ok
      have parts:=Bool.and_eq_true_iff.mp ok
      rcases Twin.Classification.SeventeenTen.FanLength.ZeroSource.split_covers actual with left|right
      · obtain ⟨v,m,b,fit,steps,depth,idx,box,window⟩:=ih _ _ left parts.1
        exact ⟨v,m,b,fit,false::steps,by simp [depth],by simpa using idx,box,window⟩
      · obtain ⟨v,m,b,fit,steps,depth,idx,box,window⟩:=ih _ _ right parts.2
        exact ⟨v,m,b,fit,true::steps,by simp [depth],by simpa using idx,box,window⟩

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

def near (W:Drawn C):=W.V (coreNode (nearLabel W.swap))
def far (W:Drawn C):=W.V (coreNode (farLabel W.swap))
def boxPoint (W:Drawn C):=ratio (near W) (far W)

theorem deep_nodes (W:Drawn C) (i:Core) : W.V (coreNode i)=reflected W.direction (scaled d (sites C i)):=by
  rw [W.raw _ (node_index.2.1 i).2.1,(original_sites C).2]
  have qeq : B17Unit22.DeepCircle.Q=(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
  simp only [B17Unit22.SecondFrontier.rho,K11.Classification.SeventeenEleven.scaled,qeq]

theorem ratio_root (W:Drawn C):root.contains (boxPoint W):=by
  have ordered : length (near W)≤length (far W):=by simpa only [near,far,deep_nodes,reflected_length] using W.near_far.1
  have non:0<sqNorm (far W):=by rw [←length_sq];apply sq_pos_of_pos;simpa only [far,deep_nodes,reflected_length] using W.sector.1
  have n:= (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.moments (X:=near W) non).2.2
  let P:=boxPoint W
  change sqNorm (near W)=(P.1^2+P.2^2)*sqNorm (far W) at n
  have le:sqNorm (near W)≤sqNorm (far W):=by simpa only [length_sq] using (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mpr ordered
  have disk:P.1^2+P.2^2≤1:=(le_of_mul_le_mul_right (by simpa only [←n,one_mul] using le : (P.1^2+P.2^2)*sqNorm (far W)≤1*sqNorm (far W)) non)
  have component (z t:ℝ) (bound:z^2+t^2≤1): -1≤z ∧ z≤1:=by
    apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg z) zero_le_one).mp
    rw [sq_abs];nlinarith only [bound,sq_nonneg t]
  obtain ⟨al,ah⟩:=component P.1 P.2 disk
  obtain ⟨bl,bh⟩:=component P.2 P.1 (by linarith only [disk])
  simpa [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle,root,P] using And.intro al (And.intro ah (And.intro bl bh))

def Remains (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (W:Drawn C):Prop:=
  ∃ s∈books,s.key=C.key ∧ s.swap=W.swap ∧
    ∃ v∈s.leaves,∃ steps:List Bool,steps.length≤20 ∧
      steps.foldl (fun k:Nat=>fun b=>2*k+if b then 1 else 0) 1=v.path ∧
      (steps.foldl Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split root).contains (boxPoint W) ∧
      ∃ a∈s.laws++v.extra,10<a.kind ∧ ¬a.holds C.key W.V

theorem bound (W : Drawn C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7) : Remains C W:=by
  obtain ⟨s,m,eq⟩:=List.any_eq_true.mp (coverage.2 C.key W.swap lo hi)
  obtain ⟨key,swap⟩:=of_decide_eq_true eq
  obtain ⟨v,mem,box,hit,steps,depth,path,atBox,window⟩:=choose s 20 1 root _ (ratio_root W) (List.all_eq_true.mp coverage_tree s m)
  obtain ⟨base,leaves⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified s m)
  have good:=List.all_eq_true.mp leaves v mem
  have full:=good;simp only [Leaf.valid,Bool.and_eq_true] at full
  have extras:=full.1.1.2
  have nozero:books.all (fun s=>s.laws.all (fun a=>decide (0<a.kind)) &&
      s.leaves.all (fun v=>v.extra.all (fun a=>decide (0<a.kind))))=true:=by native_decide
  have positive:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp nozero s m)
  refine ⟨s,m,key,swap,v,mem,steps,depth,path,atBox.symm ▸ hit,?_⟩
  by_contra! none
  apply impossible s v good W.V
  intro a used
  rw [key]
  by_cases large:10<a.kind
  · exact none a used large
  · rcases List.mem_append.mp used with inBase|more
    · exact auto_price W M cap a (key ▸ List.all_eq_true.mp base a inBase) ⟨of_decide_eq_true (List.all_eq_true.mp positive.1 a inBase),le_of_not_gt large⟩
    · exact auto_price W M cap a (key ▸ List.all_eq_true.mp extras a more)
        ⟨of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp positive.2 v mem) a more),le_of_not_gt large⟩
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
