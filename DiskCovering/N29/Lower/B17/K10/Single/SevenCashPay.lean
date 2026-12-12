module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenCashChart
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenCashChart

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.Geometry.Basic (cross length sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.Classification.OriginalArea K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r} {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

theorem common (A:Source C) (AU:Autonomous d m r D.labels S) (M:CappedMinimum 29 n r d)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (one:(origins D hb).card=1) (key:C.key=470) (s:Model) (swap:s.swap=A.chart.swap)
    (a:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Rule) (ok:scope s a=true) : a.holds 470 A.chart.V:=by
  let W:=A.chart
  simp only [scope,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨valid,roles⟩,surface⟩,edge⟩,tags⟩:=ok
  rw [←key]
  rcases of_decide_eq_true tags with low|high
  · exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.auto_price W M cap a (key.symm ▸ valid) low
  by_cases small:a.kind≤36
  · apply DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.deep_price W M coarse cap a _ ⟨high.1,small⟩
    change DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.roles C.key A.chart.swap a = true
    rwa [key,←swap]
  by_cases middle:a.kind≤45
  · exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.surface_price W M AU hn full coarse cap one a (key.symm ▸ surface) ⟨by omega,middle⟩
  have bounds:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7 ∧ 5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key:=by rw [key];native_decide
  have inside:leaf.window.contains (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.boxPoint W):=by
    simpa only [leaf,SinglePair.Leaf.window,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.rectangle,ite_eq_left (by decide : (1:Nat)≤1)] using DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ratio_root W
  exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.edges_price W A.rim M inner coarse cap s.book leaf key.symm swap inside (by native_decide)
    (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.true_chord W M AU hn coarse cap inner one bounds.1 bounds.2.1 bounds.2.2) a edge ⟨by omega,high.2⟩

theorem eval_flat {ι:Type} (V:Node→Point) (l:List ι) (t:ι→Polynomial):
    eval V (l.flatMap t)=(l.map (fun i=>eval V (t i))).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>rw [List.flatMap_cons,eval_add,ih,List.map_cons,List.sum_cons]
theorem nval (V:Node→Point) (i:Node):eval V (norm i)=sqNorm (V i):=by simp [norm,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
theorem rval (V:Node→Point) (i j:Node):eval V (rod i j)=sqDist (V i) (V j):=by simp [rod,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
theorem cval (V:Node→Point) (i j:Node):eval V (wedge i j)=cross (V i) (V j):=by simp [wedge,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
theorem aval (V:Node→Point) (i j k:Node):eval V (triangle i j k)=orient (V i) (V j) (V k)/2:=by
  simp only [triangle,eval_times,eval_add,cval];dsimp [cross,orient,vsub];push_cast;ring
theorem pval (V:Node→Point) (a b c e:Node):eval V (parallel a b c e)=cross (vsub (V b) (V a)) (vsub (V e) (V c)):=by
  simp only [parallel,eval_times,eval_add,cval];dsimp [cross,vsub];push_cast;ring

def RealStars (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C):Prop:=
  ∀ i:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node,i=20 ∨ i=21 → ∀ b:Bool,
    eval W.V ((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.star 470 i b).flatMap (fun j=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.det (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 j)))≤
      (if b then 17781/1000 else 889/100:ℝ)

theorem physical (A:Source C) (AU:Autonomous d m r D.labels S) (M:CappedMinimum 29 n r d)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (one:(origins D hb).card=1) (key:C.key=470) (s:Model) (swap:s.swap=A.chart.swap)
    (G:Geometry A s) (stars:RealStars A.chart) (r:Fee) (hp:r.ok s=true): (r.receipt s).holds G.V:=by
  have fixed:G.V∘s.fuse=G.V:=funext G.fuse
  have core:G.V∘embed=A.chart.V:=funext G.base
  change (if r.equality then eval G.V (push s.fuse (r.lines s))=(r.cost:ℝ) else eval G.V (push s.fuse (r.lines s))≤(r.cost:ℝ))
  rw [push_value,fixed]
  by_cases zero:r.mode=0
  · have ok : scope s r.common = true ∧ r.equality=r.common.equality ∧ r.cost=r.common.cost := by
      simpa [Fee.ok,zero] using hp
    obtain ⟨scopeOk,same,fee⟩ := ok
    simp only [Fee.lines,zero,push_value,core,same,fee]
    exact common A AU M hn full coarse cap inner one key s swap r.common scopeOk
  by_cases first:r.mode=1
  · obtain ⟨no,price⟩:=(of_decide_eq_true (by simpa [Fee.ok,first] using hp))
    simp only [no,Bool.false_eq_true,ite_false,Fee.lines,first,eval_flat,nval]
    exact (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.sum_len _ _ _ G.radius).trans (by exact_mod_cast price)
  by_cases second:r.mode=2
  · obtain ⟨no,price⟩:=(of_decide_eq_true (by simpa [Fee.ok,second] using hp))
    simp only [no,Bool.false_eq_true,ite_false,Fee.lines,second,eval_times,eval_flat]
    let ls:=s.nodes.filter (fun x=>x.val<10)
    have lower:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.sum_len ls (fun i=> -sqNorm (G.V i)) (-((q-1:ℚ):ℝ)^2) (fun i member=>
      neg_le_neg (G.minimum _ (List.mem_filter.mp member).1 (of_decide_eq_true (List.mem_filter.mp member).2)))
    have id (l:List Node) : (l.map (fun i=> -sqNorm (G.V i))).sum= -(l.map (fun i=>sqNorm (G.V i))).sum:=by
      induction l with
      | nil=>simp
      | cons i l ih=>simp only [List.map_cons,List.sum_cons,ih];ring
    rw [id] at lower
    have fee:-((ls.length:Nat):ℝ)*((q-1:ℚ):ℝ)^2≤(r.cost:ℝ):=by
      simpa only [ls, Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,neg_mul] using
        (Rat.cast_le (K:=ℝ)).mpr price
    simp only [nval,Rat.cast_neg,Rat.cast_one,neg_one_mul];change -(ls.map (fun i=>sqNorm (G.V i))).sum≤_
    linarith only [fee,lower]
  by_cases third:r.mode=3
  · obtain ⟨no,price⟩:=(of_decide_eq_true (by simpa [Fee.ok,third] using hp))
    simp only [no,Bool.false_eq_true,ite_false,Fee.lines,third,eval_times,eval_flat]
    rw [←List.ofFn_eq_map,List.sum_ofFn]
    simp only [cval,G.base]
    have geometry:=point_area A.chart A.rim M coarse cap key
    have fee:-(177711/10000:ℝ)≤(r.cost:ℝ):=by
      simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr price
    push_cast;linarith only [geometry,fee]
  by_cases fourth:r.mode=4
  · obtain ⟨no,tag,ij,fee⟩:=(of_decide_eq_true (by simpa [Fee.ok,fourth] using hp))
    simp only [no,Bool.false_eq_true,ite_false,Fee.lines,fourth,push_value,core,SinglePair.Rule.terms,tag]
    refine (stars r.common.i ij _).trans ?_
    have cost := (Rat.cast_le (K:=ℝ)).mpr fee
    by_cases tag : r.common.j.val=1
    · simpa only [tag,decide_true,ite_true,Rat.cast_div,Rat.cast_ofNat] using cost
    · simpa only [tag,decide_false,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_ofNat] using cost
  by_cases fifth:r.mode=5
  · obtain ⟨no,li,lj,price⟩:=(of_decide_eq_true (by simpa [Fee.ok,fifth] using hp))
    let i:Slot:=r.i
    obtain ⟨g,sg⟩:=direct (C:=C) key i
    have row:=A.chart.crosses i g sg
    have enough:((r.j:Base).val)<22:=by change r.j%54<22;omega
    have right:=row.2.2.1
    have atOther:=row.2.2.2.2.1 (r.j:Base) enough
    have fee:(0:ℝ)≤r.cost:=by exact_mod_cast price
    simp only [no,Bool.false_eq_true,ite_false,Fee.lines,fifth,eval_add,eval_times,rval,G.base,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    change sqDist (A.chart.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode i)) _+-sqDist _ _≤_
    linarith only [right,atOther,fee]
  have legal:6≤r.mode ∧ r.mode≤15 ∧ r.i<(members s.ordinary).length ∧ r.equality=decide (12≤r.mode) ∧
       (r.mode=6→3≤r.cost) ∧ (r.mode=7→2≤r.cost) ∧ (8≤r.mode ∧ r.mode≤10→0≤r.cost) ∧
       (r.mode=11→ Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi≤r.cost) ∧ (12≤r.mode ∧ r.mode≤14→ r.cost=0) ∧ (r.mode=15→ r.cost=q^2):=by
    exact of_decide_eq_true (by simpa [Fee.ok,zero,first,second,third,fourth,fifth] using hp)
  obtain ⟨lo,hi,pos,e,p6,p7,p8,p11,p12,p15⟩:=legal
  obtain ⟨wa,wab,was,pa,pab,rad,nearest,sign,area0,area1⟩:=G.ordinary r.i pos
  simp only [left,right,apex,witness,switchNode] at wa wab was pa pab rad nearest sign area0 area1
  have types:r.mode=6 ∨ r.mode=7 ∨ r.mode=8 ∨ r.mode=9 ∨ r.mode=10 ∨ r.mode=11 ∨ r.mode=12 ∨ r.mode=13 ∨ r.mode=14 ∨ r.mode=15:=by omega
  rcases types with t|t|t|t|t|t|t|t|t|t
  all_goals rw [e,t]; norm_num only [decide_true,decide_false,eq_self,ite_true,Bool.false_eq_true,ite_false,
      Fee.lines,t,eval_add,eval_times,rval,nval,pval,aval,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  · have fee:(3:ℝ)≤r.cost:=by exact_mod_cast p6 t
    linarith only [wa,wab,was,fee]
  · have fee:(2:ℝ)≤r.cost:=by exact_mod_cast p7 t
    linarith only [pa,pab,fee]
  · have fee:(0:ℝ)≤r.cost:=by exact_mod_cast p8 (by omega)
    have hit:((r.j%22:Nat):Base).val<22:=by
      change r.j%22%54<22
      omega
    have n:=nearest _ hit
    split <;> linarith only [pab,n,fee]
  · have fee:(0:ℝ)≤r.cost:=by exact_mod_cast p8 (by omega)
    linarith only [sign,fee]
  · have fee:(0:ℝ)≤r.cost:=by exact_mod_cast p8 (by omega)
    linarith only [area0,fee]
  · exact area1.trans (by exact_mod_cast p11 t)
  · rw [p12 (by omega),Rat.cast_zero];linarith only [wab]
  · rw [p12 (by omega),Rat.cast_zero];split <;> linarith only [wab,was]
  · rw [p12 (by omega),Rat.cast_zero];linarith only [pab]
  · rw [p15 t];exact_mod_cast rad
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
