module

public import DiskCovering.N29.Lower.B17.K10.Single.PairEdges
meta import DiskCovering.N29.Lower.B17.K10.Single.PairEdges

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner far)
open Geometry.Basic (cross dot sqNorm vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.Energy.Schur.Exact.HermitianSchur Geometry.Basic.OrthogonalPhase B17Unit22.SecondFrontier
open scoped BigOperators Classical Fin.NatCast

def accepted (s:Book) (v:Leaf):=radiusGood v && (s.laws++v.extra).all (fun a=>
    a.valid s.key && roles s.key s.swap a && surface a s.key && edgeScope a s v && rectangleValid a s v &&
      decide (1≤a.kind ∧ a.kind≤10 ∨ 24≤a.kind ∧ a.kind≤57))
theorem accepted_all : books.all (fun s=>s.leaves.all (accepted s))=true:=by native_decide
theorem useful_keys : ∀ k:Cell,∀ b:Bool, (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 ∧ (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=7)) →
    books.any (fun s=>decide (s.key=k ∧ s.swap=b))=true:=by
  intro k b h;exact coverage.2 k b h.1 h.2

noncomputable section
variable {n:Nat} {d:Fin n→Point} {R:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m R}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d R}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem cross_pair (V:Node→Point) (a b c e:Node):
    eval V (products (difference b a) (difference e c) im)=cross (vsub (V b) (V a)) (vsub (V e) (V c)):=by
  simp [products,difference,eval_add,eval_times,im,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,cross,vsub]
  ring

theorem disk_value (V:Node→Point) (X Y z:Node) (sg:ℚ) (c:ℚ):
    let e:=difference Y X;let t:=edgeTri X Y z
    eval V (products t t re++times (-1/4) (rod X Y)++times (-2*c*sg) (products e t im))=
      sqNorm (vsub (V z) (Geometry.Circle.EqualRadiusBisector.middle (V X) (V Y)))-sqDist (V X) (V Y)/4-
        2*(c:ℝ)*(sg:ℝ)*cross (vsub (V Y) (V X)) (vsub (V z) (Geometry.Circle.EqualRadiusBisector.middle (V X) (V Y))):=by
  simp only [products,edgeTri,difference,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    eval_add,eval_times,rod_value,re_value,im_value]
  dsimp [sqNorm,dot,cross,Geometry.Circle.EqualRadiusBisector.middle,vsub,sqDist];push_cast;ring

theorem edges_price (W:Drawn C) (wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n R d)
    (inner:Inner D S) (coarse:10/49≤R) (cap:R≤(Root.cap:ℝ))
    (s:Book) (v:Leaf) (key:s.key=C.key) (sw:s.swap=W.swap) (inBox:v.window.contains (boxPoint W))
    (rad:radiusGood v=true) (chord:0<sqDist (near W) (far W) ∧ (priceL C.key:ℝ)^2≤sqDist (near W) (far W))
    (a:Rule) (good:edgeScope a s v=true) (range:46≤a.kind ∧ a.kind≤51) : a.holds C.key W.V:=by
  have bound:=(of_decide_eq_true good) range
  simp only [key,sw] at bound
  obtain ⟨plain,l46,l47,l48,first,crossFee,arcFee⟩:=bound
  rw [Rule.holds,plain,ite_eq_right (by decide : ¬false=true)]
  let x:=coreNode (nearLabel W.swap);let y:=coreNode (farLabel W.swap)
  let j:Slot10:=a.i.val;let h:Fin 5:=a.j.val;let k:=j+((Arc.step h).val:Slot10)
  have tags:a.kind=46 ∨ a.kind=47 ∨ a.kind=48 ∨ a.kind=49 ∨ a.kind=50 ∨ a.kind=51:=by omega
  rcases tags with t|t|t|t|t|t
  · obtain ⟨i,b,fee⟩:=l46 t
    simp only [Rule.terms,t,i,b,eval_times,rod_value,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    exact (neg_le_neg chord.2).trans (by exact_mod_cast fee)
  · obtain ⟨fc,gc,op,prices⟩:=l47 t
    have f:=original_seam W _ _ _ _ fc;have g:=original_seam W _ _ _ _ gc
    simp only [Rule.terms,t,eval_add,norm_value]
    rcases prices with weak|⟨ten,bp,proj⟩
    · have aa:=end_cost W _ _ f;have bb:=end_cost W _ _ g
      have quote:2*(286/100:ℝ)^2≤(a.cost:ℝ):=by
        simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using
          (Rat.cast_le (K:=ℝ)).mpr weak
      linarith only [aa,bb,quote]
    · exact (endpoint_pair W v inner rad inBox chord.1 _ _ _ _ f g op bp proj).trans (by exact_mod_cast ten)
  · obtain ⟨i,yid,face,sp,lp,fit,fee⟩:=l48 t
    have packet:=original_seam W a.f x y a.j face
    have cut:(1/4+(slope C.key:ℝ)^2)*sqDist (near W) (far W)≥1:=by
      have initial:1≤(1/4+(slope C.key:ℝ)^2)*(priceL C.key:ℝ)^2:=by
        simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
          (Rat.cast_le (K:=ℝ)).mpr fit
      exact initial.trans (mul_le_mul_of_nonneg_left chord.2 (by positivity))
    have pay:=Seam.oriented_disk packet.sign.1 packet.sign.2 chord.1 cut (by exact_mod_cast sp)
      packet.eq1 packet.eq2 packet.cap
    simp only [Rule.terms,t,i,yid,disk_value]
    exact pay.trans (by exact_mod_cast fee)
  · have hit : deepSide C j (chief C.key j) := first (by omega)
    have lever:=(Seam.anchorSides W j (chief C.key j) hit).1
    simp only [Rule.terms,t,ite_true,eval_times,cross_pair,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    exact (neg_nonpos.mpr lever).trans (by exact_mod_cast crossFee (Or.inl t))
  · have hit : deepSide C j (chief C.key j) := first (by omega)
    have lever:=(Seam.anchorSides W j (chief C.key j) hit).2
    have different : (50:Nat) ≠ 49 := by decide
    simp only [Rule.terms,t,ite_eq_right different,eval_times,cross_pair,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    exact (neg_nonpos.mpr lever).trans (by exact_mod_cast crossFee (Or.inr t))
  · obtain ⟨right,fee⟩:=arcFee t
    have amount:=Arc.original W wind M coarse cap (first (by omega)) right h (show k=j+((Arc.step h).val:Slot10) from rfl)
    simp only [Rule.terms,t,eval_add,eval_times,re_value,im_value,Rat.cast_neg]
    have paid : ((q-2:ℚ):ℝ)^2*((Arc.bank.get h).intercept:ℝ)≤(a.cost:ℝ) := by
      simpa only [Rat.cast_mul,Rat.cast_pow] using (Rat.cast_le (K:=ℝ)).mpr fee
    apply le_trans _ paid
    linarith only [amount]

theorem original_rule (W:Drawn C) (wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n R d)
    (A:Autonomous d m R D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤R)
    (cap:R≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (lo:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7) (many:5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key)
    (s:Book) (v:Leaf) (key:s.key=C.key) (swap:s.swap=W.swap) (inBox:v.window.contains (boxPoint W))
    (rad:radiusGood v=true) (a:Rule) (valid:(a.valid s.key && roles s.key s.swap a && surface a s.key && edgeScope a s v && rectangleValid a s v &&
      decide (1≤a.kind ∧ a.kind≤10 ∨ 24≤a.kind ∧ a.kind≤57))=true) :
    a.holds s.key W.V:=by
  have chord:=true_chord W M A hn coarse cap inner one lo hi many
  simp only [Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨ok,role⟩,surface⟩,ed⟩,rect⟩,types⟩:=valid
  rw [key]
  rcases of_decide_eq_true types with low|high
  · exact auto_price W M cap a (key ▸ ok) low
  · by_cases d:a.kind≤36
    · exact deep_price W M coarse cap a (by simpa only [key,swap] using role) ⟨high.1,d⟩
    by_cases f:a.kind≤45
    · exact surface_price W M A hn full coarse cap one a (key ▸ surface) ⟨by omega,f⟩
    by_cases e:a.kind≤51
    · exact edges_price W wind M inner coarse cap s v key swap inBox rad chord a ed ⟨by omega,e⟩
    exact rect_price W inner s v key swap inBox rad a rect ⟨by omega,high.2⟩

theorem leaf_closed (W:Drawn C) (wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n R d)
    (A:Autonomous d m R D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤R)
    (cap:R≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (lo:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7) (many:5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key)
    (s:Book) (v:Leaf) (key:s.key=C.key) (swap:s.swap=W.swap) (inBox:v.window.contains (boxPoint W))
    (legal:v.valid s=true) (acc:accepted s v=true) : False:=by
  obtain ⟨rad,rows⟩:=Bool.and_eq_true_iff.mp acc
  apply impossible s v legal W.V
  intro a mem
  exact original_rule W wind M A hn full coarse cap inner one lo hi many s v key swap inBox rad a
    (List.all_eq_true.mp rows a mem)

theorem chart_closed (W:Drawn C) (wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n R d)
    (A:Autonomous d m R D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤R)
    (cap:R≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (lo:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7) (many:5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key)
    (s:Book) (sm:s∈books) (key:s.key=C.key) (swap:s.swap=W.swap) : False:=by
  obtain ⟨v,vm,b,inside,steps,len,code,path,fit⟩:=choose s 20 1 root _ (ratio_root W) (List.all_eq_true.mp coverage_tree s sm)
  have inBox:v.window.contains (boxPoint W):=fit ▸ inside
  have verifiedBook:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified s sm)
  have legal:=List.all_eq_true.mp verifiedBook.2 v vm
  exact leaf_closed W wind M A hn full coarse cap inner one lo hi many s v key swap inBox legal
    (List.all_eq_true.mp (List.all_eq_true.mp accepted_all s sm) v vm)

theorem excluded_mark (W:Drawn C) (wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n R d)
    (A:Autonomous d m R D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤R)
    (cap:R≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1) :
    ¬∃ s∈books,s.key=C.key ∧ s.swap=W.swap:=by
  rintro ⟨s,sm,key,swap⟩
  have grades:books.all (fun t=>decide (5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low t.key ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high t.key≤7 ∧ 5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high t.key))=true:=by native_decide
  obtain ⟨lo,hi,many⟩:=of_decide_eq_true (List.all_eq_true.mp grades s sm)
  exact chart_closed W wind M A hn full coarse cap inner one (key ▸ lo) (key ▸ hi) (key ▸ many) s sm key swap

theorem low_five (W:Drawn C) (wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n R d)
    (A:Autonomous d m R D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤R)
    (cap:R≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7) : False:=by
  obtain ⟨s,mem,g⟩:=List.any_eq_true.mp (useful_keys C.key W.swap ⟨lo,hi⟩)
  obtain ⟨k,b⟩:=of_decide_eq_true g
  exact chart_closed W wind M A hn full coarse cap inner one (by omega) (by omega) (by omega) s mem k b
def firstSixes : List Cell:=[223,247,289,336]
theorem first_keys : ∀ k∈firstSixes,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=6 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 ∧ ∀ b:Bool,
    books.any (fun s=>decide (s.key=k ∧ s.swap=b))=true:=by native_decide

/-- Same original frontier, reflected physical slots and one common chart. -/
theorem original_closed (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M:CappedMinimum 29 n R d)
    (A:Autonomous d m R D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤R)
    (cap:R≤(Root.cap:ℝ)) (inner:Inner D S) (adj:Adjacent D S) (linked:decide (∃ f∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key,10∈f ∧ 11∈f)=true)
    (one:(origins D hb).card=1) :
    ¬((Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5 ∧ (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7)) ∨ C.key∈firstSixes):=by
  obtain ⟨F⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.frame M cap adj
  obtain ⟨L⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.original F C inner linked
  obtain ⟨Z⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.winding C F L M cap
  obtain ⟨W,atFrame⟩:=actual_with_frame C M A cap inner adj F
  let Winding : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C:=atFrame.symm ▸ Z
  rintro (⟨lo,hi⟩|six)
  · exact low_five W Winding M A hn full coarse cap inner one lo hi
  · obtain ⟨lo,hi,charts⟩:=first_keys C.key six
    obtain ⟨s,m,eq⟩:=List.any_eq_true.mp (charts W.swap)
    obtain ⟨key,b⟩:=of_decide_eq_true eq
    exact chart_closed W Winding M A hn full coarse cap inner one (by omega) (by omega) (by omega) s m key b

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
