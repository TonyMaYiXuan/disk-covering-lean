module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenContactPrices
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenContactPrices

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.Geometry.Basic.OrthogonalPhase K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r} {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

def left (s:Model) (i:Nat):=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode (s.station i-1))
def right (s:Model) (i:Nat):=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode (s.station i))
def apex (s:Model) (i:Nat):=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.shellNode (s.station i))
def witness (i:Nat):Node:=((54+i:Nat):Node)
def switchNode (s:Model) (i:Nat):Node:=((54+(members s.ordinary).length+i:Nat):Node)

structure Geometry (A:Source C) (s:Model) where
  V : Node→Point
  base : ∀ i,V (embed i)=A.chart.V i
  fuse : ∀ i,V (s.fuse i)=V i
  radius : ∀ i∈s.nodes,sqNorm (V i)≤((q+1:ℚ):ℝ)^2
  minimum : ∀ i∈s.nodes,i.val<10 → ((q-1:ℚ):ℝ)^2≤sqNorm (V i)
  ordinary : ∀ i,i<(members s.ordinary).length →
    let X:=V (left s i);let Y:=V (right s i);let Z:=V (apex s i)
    let w:=V (witness i);let p:=V (switchNode s i)
    sqDist w X≤1 ∧ sqDist w X=sqDist w Y ∧ sqDist w X=sqDist w Z ∧ sqDist p X≤1 ∧
    sqDist p X=sqDist p Y ∧ sqNorm p=(q:ℝ)^2 ∧
    (∀ k:Base,k.val<22→sqDist p X≤sqDist p (V (embed k))) ∧ 0≤cross (vsub Y X) (vsub w p) ∧
    0≤orient Z X Y/2 ∧ orient Z X Y/2≤(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ)

theorem members_mem (mask:Nat) (j:Slot) : j∈members mask ↔ j∈marked mask:=by
  simp [members,marked]

theorem actual_chart (A:Source C) (M:CappedMinimum 29 n r d) (AU:Autonomous d m r D.labels S)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (key:C.key=470) (s:Model)
    (hz:s.zero=A.ticket.zeros) (ho:s.ordinary=A.ticket.ordinary) (sw:s.swap=A.chart.swap) (rv:s.rev=A.reverse)
    (count:(members s.zero).length≤1 ∧ (members s.ordinary).length≤2) : Nonempty (Geometry A s):=by
  let W:=A.chart
  let K:=(members s.ordinary).length
  let j:Nat→Slot:=s.station
  have address (v:Slot):shift v s.pose=shellAt A.chart.swap A.reverse (9+v):=by
    change shellAt s.swap s.rev _=_;rw [sw,rv]
  have exactAt (i:Nat) (hi:i<K):Contact C (j i):=by
    let h:Fin K:=⟨i,hi⟩
    let a:Slot:=(members s.ordinary).get h
    have matched:a∈marked A.ticket.ordinary:=ho ▸ ((members_mem s.ordinary _).mp (List.get_mem _ h))
    have raw:=A.normal a matched
    have idx:(members s.ordinary)[i]?.getD 0=a:=by
      rw [List.getElem?_eq_getElem hi]
      rfl
    rw [show j i=shift a s.pose by change shift ((members s.ordinary)[i]?.getD 0) s.pose=shift a s.pose;rw [idx],address];exact raw
  let F (i:Nat):=verts (outside C (j i))
  let tx:=fun h:Fin n=>DiskCovering.Geometry.Basic.OrthogonalPhase.reflected W.direction (scaled d h)
  let w (i:Nat):Point:=if h:i<K then DiskCovering.Geometry.Basic.OrthogonalPhase.reflected W.direction
    (W.frame.center ⟨F i,outside_real (j i) (exactAt i h)⟩) else (0,0)
  let z (i:Nat):Point:=if h:i<K then DiskCovering.Geometry.Basic.OrthogonalPhase.reflected W.direction (Classical.choose (exactAt i h).2) else (0,0)
  let V:Node→Point:=fun u=>if u.val<54 then W.V (u.val:Base) else if u.val-54<K then w (u.val-54) else z (u.val-54-K)
  have base (i:Base):V (embed i)=W.V i:=by simp [V,embed,i.isLt]
  have edge (i:Nat) (hi:i<K): V (witness i)=w i ∧ V (switchNode s i)=z i:=by
    have k2:K≤2:=count.2
    have u:(witness i).val=54+i:=Nat.mod_eq_of_lt (by omega)
    have v:(switchNode s i).val=54+K+i:=Nat.mod_eq_of_lt (by omega)
    have u0:¬54+i<54:=by omega
    have v0:¬54+K+i<54:=by omega
    have u1:54+i-54=i:=by omega
    have v1:54+K+i-54=K+i:=by omega
    have v2:¬K+i<K:=by omega
    have v3:K+i-K=i:=by omega
    simp only [V,u,v,ite_eq_right u0,ite_eq_right v0,u1,v1,ite_eq_left hi,ite_eq_right v2,v3,and_self]
  have trueRows (i:Nat) (hi:i<K) :
      let X:=V (left s i);let Y:=V (right s i);let Z:=V (apex s i)
      let u:=V (witness i);let v:=V (switchNode s i)
      sqDist u X≤1 ∧ sqDist u X=sqDist u Y ∧ sqDist u X=sqDist u Z ∧ sqDist v X≤1 ∧
      sqDist v X=sqDist v Y ∧ sqNorm v=(q:ℝ)^2 ∧
      (∀ k:Base,k.val<22→sqDist v X≤sqDist v (V (embed k))) ∧ 0≤cross (vsub Y X) (vsub u v) ∧
      0≤orient Z X Y/2 ∧ orient Z X Y/2≤(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ):=by
    let x:=provider C (j i-1);let y:=provider C (j i);let a:=stationSite C (j i)
    have real:=exactAt i hi
    let mem:=outside_real (j i) real
    let qx:=Classical.choose real.2
    let u:=W.frame.center ⟨F i,mem⟩
    have rho_eq (t : Fin n) : B17Unit22.SecondFrontier.rho d t = scaled d t := by
      have qeq : B17Unit22.DeepCircle.Q = (q:ℝ) := by norm_num [B17Unit22.DeepCircle.Q,q]
      rw [B17Unit22.SecondFrontier.rho,scaled,qeq]
    have center (t:Fin n) (hit:t∈F i): sqDist u (scaled d t)≤1 ∧ ∀ k,sqDist u (scaled d t)≤sqDist u (scaled d k):=by
      have row:=W.frame.nearest_paid ⟨F i,mem⟩ t hit
      rw [←rho_eq]
      refine ⟨row.2.trans (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.global_scale M cap),?_⟩
      intro k
      rw [←rho_eq]
      exact row.1 k
    have xx:=center x (by simp [x,F,outside,verts]);have yy:=center y (by simp [y,F,outside,verts])
    have zz:=center a (by simp [a,F,outside,verts])
    obtain ⟨rad,nearest⟩:=Classical.choose_spec real.2
    have nx:=nearest x (by simp [x,provider]);have ny:=nearest y (by simp [y,provider])
    have dist (a b:Point):sqDist (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected W.direction a) (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected W.direction b)=sqDist a b:=reflected_distance ..
    have vec (k:Base) (h:k.val<22):W.V k=tx (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.label C k):=pushed W k h
    have paid:=real_area W AU (j i) real
    have positive:0<DiskCovering.N29.Lower.Classification.OriginalArea.area W.T d (F i):=by
      rw [DiskCovering.N29.Lower.Classification.OriginalArea.area,dite_eq_left mem];change 0<orient (p d _) (p d _) (p d _)/2
      unfold p;rw [scaled_orient];exact div_pos (mul_pos (sq_pos_of_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])) (W.positive ⟨F i,mem⟩)) (by norm_num)
    have upper:=Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.area_cap C M cap W.T mem
    have surf:orient (tx a) (tx x) (tx y)/2=DiskCovering.N29.Lower.Classification.OriginalArea.area W.T d (F i):=by
      change orient _ _ _/2=_ at paid
      simpa only [raw_station,raw_provider,tx,a,x,y,F] using paid
    dsimp only
    simp only [left,right,apex,base,raw_provider,raw_station,(edge i hi).1,(edge i hi).2,w,z,dite_eq_left hi]
    have nrm:sqNorm (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected W.direction qx)=(q:ℝ)^2:=by
      rw [←length_sq,reflected_length,length_sq];exact rad
    refine ⟨by simpa only [dist] using xx.1,by simpa only [dist] using le_antisymm (xx.2 y) (yy.2 x),
      by simpa only [dist] using le_antisymm (xx.2 a) (zz.2 x),by simpa only [dist] using nx.1,
      by simpa only [dist] using le_antisymm (nx.2 y) (ny.2 x),nrm,?_,?_,positive.le.trans surf.ge,surf.le.trans upper⟩
    · intro k hk;rw [vec k hk];simpa only [tx,dist] using nx.2 (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.label C k)
    · apply normal_sign (by change 0<orient (tx a) (tx x) (tx y);linarith only [surf,positive])
      · simpa only [dist] using le_antisymm (xx.2 y) (yy.2 x)
      · simpa only [dist] using le_antisymm (nx.2 y) (ny.2 x)
      · simpa only [tx,dist] using le_antisymm (xx.2 a) (zz.2 x)
      · simpa only [tx,dist] using nx.2 a
  have fused (i:Node):V (s.fuse i)=V i:=by
    dsimp only [Model.fuse]
    split_ifs with h
    · obtain ⟨non,rfl⟩:=h
      have verified:bank.all (fun b=>decide (b.zeros≠0 → (members b.zeros).length=1))=true:=by native_decide
      have len:=(of_decide_eq_true (List.all_eq_true.mp verified A.ticket A.listed)) (hz ▸ non)
      rw [←hz] at len
      let a:=((members s.zero)[0]?).getD 0
      have entry:a∈marked A.ticket.zeros:=by
        rw [←hz,←members_mem];have h:0<(members s.zero).length:=by omega
        simp [a,h]
      have aligned:=A.zeros a entry
      simp only [base,raw_provider]
      have same:provider C (shift a s.pose-1)=provider C (shift a s.pose):=by rw [address];exact aligned
      rw [same]
    · rfl
  refine ⟨⟨V,base,fused,?_,?_,trueRows⟩⟩
  · intro i h
    have hsz:=(of_decide_eq_true (List.mem_filter.mp h).2).1
    by_cases small:i.val<54
    · let k:Base:=⟨i.val,small⟩
      have eq:embed k=i:=Fin.ext rfl
      rw [←eq,base]
      have all:∀ t:Base,t∈DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.active 470:=by native_decide
      exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.active_cap W M k (key.symm ▸ all k)
    by_cases lo:i.val-54<K
    · let j:=i.val-54
      have id:i=witness j:=by apply Fin.ext;change i.val=(54+j)%58;rw [Nat.mod_eq_of_lt (by have h:=i.isLt;dsimp [j];omega)];dsimp [j];omega
      have h0:0≤length (V i):=length_nonneg _
      have distance : length (vsub (V i) (V (left s j))) ≤ 1 := by
        apply (sq_le_sq₀ (length_nonneg _) zero_le_one).mp
        rw [length_sq]
        change sqDist (V i) (V (left s j)) ≤ 1^2
        simpa only [one_pow,←id] using (trueRows j lo).1
      have own: length (V (left s j))≤441631/100000:=by rw [left,base];exact (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ar_radii W M coarse cap _).1.2
      have tr:=length_vsub_triangle (V i) (V (left s j)) (0,0)
      have zero (a : Point) : vsub a (0,0) = a := by apply Prod.ext <;> simp [vsub]
      rw [zero,zero] at tr
      rw [←length_sq]
      apply pow_le_pow_left₀ h0;norm_num [q] at *;linarith only [tr,own,distance]
    · let j:=i.val-54-K
      have capj:j<K:=by change i.val<54+2*K at hsz;omega
      have id:i=switchNode s j:=by apply Fin.ext;change i.val=(54+K+j)%58;rw [Nat.mod_eq_of_lt (by have hi:=i.isLt;omega)];omega
      rw [id,(trueRows j capj).2.2.2.2.2.1];norm_num [q]
  · intro i _ lo
    let k:Ring:=⟨i.val,lo⟩
    have eq:embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode k)=i:=Fin.ext (by exact Nat.mod_eq_of_lt (by omega))
    rw [←eq,base,←length_sq]
    simpa only [Rat.cast_sub,Rat.cast_one] using
      pow_le_pow_left₀ (by norm_num [q]) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ar_radii W M coarse cap k).1.1 2
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
