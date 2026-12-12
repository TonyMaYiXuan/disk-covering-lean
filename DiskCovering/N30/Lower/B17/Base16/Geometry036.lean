module

public import DiskCovering.N30.Lower.B16.SingleCap.Shell10
meta import DiskCovering.N30.Lower.B16.SingleCap.Shell10
public import DiskCovering.N30.Lower.B16.SingleCap.Shell11
meta import DiskCovering.N30.Lower.B16.SingleCap.Shell11
public import DiskCovering.N30.Lower.B16.SingleCap.Shell12
meta import DiskCovering.N30.Lower.B16.SingleCap.Shell12
public import DiskCovering.N30.Lower.B17.Base16.Geometry024
meta import DiskCovering.N30.Lower.B17.Base16.Geometry024
public import DiskCovering.N30.Lower.B17.Base16.Geometry027
meta import DiskCovering.N30.Lower.B17.Base16.Geometry027
public import DiskCovering.N30.Lower.B17.Base16.Geometry035
meta import DiskCovering.N30.Lower.B17.Base16.Geometry035
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Energy.Schur.SharedSchurKernel
noncomputable section

def rows := Shell10Shared.rows ++ Shell11Shared.rows ++ Shell11Terminal.rows ++ Shell12Shared.rows ++ Shell12Terminal.rows

theorem accepted {p : Price} (member : p∈rows) : check p=true := by
  have all : rows.all check=true := by
    simp only [rows,List.all_append,Shell10Shared.checked.2,Shell11Shared.checked.2,Shell11Terminal.checked.2,
      Shell12Shared.checked.2,Shell12Terminal.checked.2,Bool.and_true]
  exact List.all_eq_true.mp all p member

theorem size : rows.length=2029 := by
  rw [rows,List.length_append,List.length_append,List.length_append,List.length_append,Shell10Shared.checked.1,
    Shell11Shared.checked.1,Shell11Terminal.checked.1,Shell12Shared.checked.1,Shell12Terminal.checked.1]

def slot (k : ℕ) (back : Bool) (i : ℕ) := if back then k-1-i else i

def label {n : ℕ} (H : RadialStrictVoronoiCover n radius) {Q : Finset (Fin H.m)}
    (P : Data H.center Q) (k : ℕ) (back : Bool) (deep : Fin 4→Fin H.m) (v : ℕ) :=
  if v<k then P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P (slot k back v)) else deep (deepSlot k v)

/-- The same assignment of interior sites and indexed Voronoi triangles is
used for all rods of a patch, including the shared sides of two deep fans. -/
structure Mount {n : ℕ} (H : RadialStrictVoronoiCover n radius) {Q : Finset (Fin H.m)}
    (P : Data H.center Q) (p : Price) (back : Bool) where
  deep : Fin 4→Fin H.m
  face : Fin 16→H.Face
  incident : ∀ l∈p.legs, label H P p.ring.k back deep l.vertex ∈ (face l.face).val

def Triangle.sites {α : Type*} [DecidableEq α] (f : Triangle) (v : ℕ→α) : Finset α :=
  {v f.a,v f.b,v f.c}

def Price.matches {α : Type*} [DecidableEq α] (p : Price) (v : ℕ→α) (table : Finset (Finset α)) : Bool :=
  p.faces.all fun f => decide (f.sites v ∈ table)

/-- Recover every joint face witness directly by looking up the labelled triangle
in the original central face set. The ordering in a price is the witness ordering. -/
theorem mount_of_matches {n : ℕ} (H : RadialStrictVoronoiCover n radius) {Q : Finset (Fin H.m)}
    (P : Data H.center Q) (p : Price) (small : p.faces.length≤16) (back : Bool) (deep : Fin 4→Fin H.m)
    (matchFaces : p.matches (label H P p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets H.center Q)=true) :
    Nonempty (Mount H P p back) := by
  let v := label H P p.ring.k back deep
  have real (f : Triangle) (occur : f∈p.faces) : f.sites v ∈ voronoiFaces H.center := by
    have inside : f.sites v ∈ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets H.center Q :=
      of_decide_eq_true (List.all_eq_true.mp matchFaces f occur)
    exact (Finset.mem_filter.mp inside).1
  let original (i : Fin 16) : H.Face :=
    if hi : i.val<p.faces.length then
      ⟨p.faces[i.val].sites v,real _ (List.getElem_mem hi)⟩
    else P.outsideFace ⟨0,by have := P.size_ge_three;omega⟩
  refine ⟨⟨deep,original,?_⟩⟩
  intro l hl
  obtain ⟨⟨f,j⟩,used,leg⟩ := List.mem_flatMap.mp hl
  have atj := List.mk_mem_zipIdx_iff_getElem?.mp used
  have jl : j<p.faces.length := List.snd_lt_of_mem_zipIdx used
  have j16 := jl.trans_le small
  have tag : p.faces[j]=f := by
    rw [List.getElem?_eq_getElem jl] at atj
    exact Option.some.inj atj
  simp only [Triangle.legs,List.mem_cons,List.not_mem_nil,or_false] at leg
  rcases leg with rfl | rfl | rfl <;>
    simp [original,Nat.mod_eq_of_lt j16,jl,tag,Triangle.sites,v]

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "r₀" => optimalRadius M.count

theorem mount_rods (p : Price) {c : ℕ} (R : Rim (original M).val p.ring.k c) {back : Bool}
    (mount : Mount (original M).val R.P p back) (z : Site→Point) (move : Point→Point)
    (iso : ∀ u v, sqDist (move u) (move v)=sqDist u v)
    (shells : ∀ i, i<p.ring.k → z (shell p.ring.k i)=
      move (originalCenter M (R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (slot p.ring.k back i))))) :
    ∃ y : Fin 76→Point, y ∘ Fin.castAdd 20=z ∧ ∀ l∈p.legs,
      sqDist (y (witnessSlot l.face)) (y (vertexSlot p.ring.k l.vertex))≤r₀^2 := by
  let deep := fun i : Fin 4 => move (originalCenter M (mount.deep i))
  let witness := fun j : Fin 16 => move (originalWitness M (mount.face j))
  let y : Fin 76→Point := @Fin.addCases 56 20 (fun _ => Point) z (@Fin.addCases 4 16 (fun _ => Point) deep witness)
  refine ⟨y,funext (fun i => by dsimp only [Function.comp_apply,y]; exact Fin.addCases_left i),?_⟩
  intro l hl
  have fw : y (witnessSlot l.face)=move (originalWitness M (mount.face l.face)) := by
    simp only [y,witnessSlot,Fin.addCases_right,witness]
  have lv : y (vertexSlot p.ring.k l.vertex)=move (originalCenter M (label (original M).val R.P p.ring.k back mount.deep l.vertex)) := by
    by_cases inner : l.vertex<p.ring.k
    · simp only [vertexSlot,label,ite_eq_left inner,y,Fin.addCases_left]
      exact shells _ inner
    · simp only [vertexSlot,label,ite_eq_right inner,y,Fin.addCases_right,Fin.addCases_left,deep]
  rw [fw,lv,iso]
  exact physical_face_rod M (mount.face l.face) ⟨_, mount.incident l hl⟩

theorem physical_split_of_budget (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0) {w : Classification.FaceStressModel.Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (empty : originalRuns M w=∅) (p : Price) (ck : checkedBudget p=true)
    (size : p.ring.k=P.size) (back : Bool)
    (word : digits p.ring.k p.ring.code = if back then (sourceWord M P full).reverse else sourceWord M P full)
    (chart : Nonempty (Mount D P p back)) (o d:ℕ)
    (rate:p.ring.debit*p.ring.corePrice≤o*p.ring.ownerPrice+d*p.ring.corePrice)
    (outside:OwnerDebit M o) (available:PhysicalCredit M d) : False := by
  let B := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn (show Classification.B17Profile.Outer.SeventeenProfile.ears D≤1 by omega)
  let c := sourceCode M P full
  obtain ⟨R,⟨mount⟩⟩ : ∃ R : Rim (original M).val p.ring.k c, Nonempty (Mount (original M).val R.P p back) := by
    rw [size]
    exact source_property M hn hb P full B zero (fun H _ P' => Nonempty (Mount H P' p back)) chart
  have h : Bounds p := budgetBounds ck
  have debit := debit_of_credit M R available
  let z := Individual.MinimumPlacement.points M R
  have upper : r₀^2 ≤ (radiusCap:ℝ)^2 :=
    pow_le_pow_left₀ (show 0≤r₀ by linarith only [M.above_fifth]) (radius_bound M).le 2
  have digits_eq : digits p.ring.k c=sourceWord M P full := by
    rw [size]; exact decode_source M P full B
  cases back with
  | false =>
    have same : digits p.ring.k p.ring.code=digits p.ring.k c := word.trans digits_eq.symm
    have rods := Individual.MinimumPlacement.contacts M R S A empty h.small
    have install : Contacts z r₀ p.ring.k p.ring.code := by
      refine ⟨rods.tight,?_,?_⟩
      · simpa only [same] using rods.face
      · simpa only [same] using rods.inward
    obtain ⟨y,initial,legs⟩ := mount_rods M p R mount z id (fun _ _ => rfl)
      (fun i _ => shell_point M R h.small i)
    exact excluded_of_split p ck z y r₀ initial upper install o d rate (outer_paid M R outside) (core M R h.small debit)
      (fun i => by dsimp only [z]; rw [Individual.MinimumPlacement.pin,pin_unit]) (joint M R) legs
  | true =>
    have same : digits p.ring.k p.ring.code=(digits p.ring.k c).reverse := by
      rw [digits_eq]; exact word
    obtain ⟨z',rods,unit,floor,own,central,shells⟩ :=
      Individual.ReflectedPlacement.measured_reverse M R h.small h.digits same S A empty
    have keep (u v : Point) : sqDist (reflectPoint u) (reflectPoint v)=sqDist u v := by
      dsimp [reflectPoint,sqDist]; ring
    obtain ⟨y,initial,legs⟩ := mount_rods M p R mount z' reflectPoint keep
      (fun i hi => (shells i hi).trans (congrArg reflectPoint (shell_point M R h.small _)))
    exact excluded_of_split p ck z' y r₀ initial upper rods o d rate (own.trans_le (outer_paid M R outside))
      (central.trans_le (core M R h.small debit)) unit ((joint M R).trans_eq floor.symm) legs

theorem physical_of_budget (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0) {w : Classification.FaceStressModel.Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (empty : originalRuns M w=∅) (p : Price) (ck : checkedBudget p=true)
    (size : p.ring.k=P.size) (back : Bool)
    (word : digits p.ring.k p.ring.code = if back then (sourceWord M P full).reverse else sourceWord M P full)
    (chart : Nonempty (Mount D P p back)) (available : PhysicalCredit M p.ring.debit) : False := by
  apply physical_split_of_budget M hn hb P full zero S A empty p ck size back word chart 0 p.ring.debit (by simp) _ available
  simp only [OwnerDebit,Nat.cast_zero,zero_div,mul_zero]
  exact Finset.sum_nonneg (fun f _=>sub_nonneg.mpr (B15.PositiveCells.OriginalRows.face_upper_precise M f))

theorem physical (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0) {w : Classification.FaceStressModel.Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (empty : originalRuns M w=∅) (p : Price) (member : p∈rows)
    (size : p.ring.k=P.size) (back : Bool)
    (word : digits p.ring.k p.ring.code = if back then (sourceWord M P full).reverse else sourceWord M P full)
    (chart : Nonempty (Mount D P p back)) (available : PhysicalCredit M p.ring.debit) : False :=
  physical_of_budget M hn hb P full zero S A empty p (budget_of_check (accepted member)) size back word chart available

def Restrictions (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center) : Prop :=
  ∀ (start : Fin P.size) (back : Bool) (p : Price), p∈rows → p.ring.k=P.size →
    let R := Individual.CyclicPlacement.patch P start
    let word := sourceWord M R full
    digits p.ring.k p.ring.code=(if back then word.reverse else word) →
    ∀ deep : Fin 4→Fin M.diagram.m,
      p.matches (label D R p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))=false

theorem restrictions (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0) {w : Classification.FaceStressModel.Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (empty : originalRuns M w=∅) : Restrictions M P full := by
  dsimp only [Restrictions]
  intro start back p member size word deep
  have credit : PhysicalCredit M p.ring.debit := (conditions (accepted member)).free.symm ▸ credit_zero M
  let R := Individual.CyclicPlacement.patch P start
  cases eq : p.matches (label D R p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) with
  | false => rfl
  | true =>
    exact (physical M hn hb R full zero S A empty p member size back word
      (mount_of_matches D R p (conditions (accepted member)).faces back deep eq) credit).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenFinalData

def keys : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨19410, #[⟨19410, r"0^8S*0RflN1@cBI5(?0jWkf;WcT[dULW/:vi/WTY&w@DJLr-%*k.[zDPlHkqSx:$vgjA1+UgJt-qXVN7X,v5#N#jXKqC:/#Vo4-;$N5s_lTqSp(Qt@LsU;(Z$_(9.n,WOkWU*]%4FU!wY-0o;wl3MAS!9%6km6h#kYWP=Q6r9pB&?34N=m85G+@iw%=U/Wf@aN#55/vJsHuA@t/f!0B9^C^K;D#Q2/M^S3sxW!A??lflI=aEgawQgsAuF]!GCAX/ffMPP?ZD[!;efLr=?^%=dw=W!5k-VoWOu=-8Y]?ljNC$j0!.sP?J*&m$YcB!HX?!(6L5/*6rhx)]PR#?rBP^He]m/*0D/ROH#.,xVaa!v@Y6Kv9~T&?66k/QDl;/!DB^0gCm0GAj[j76&yjxL~#mXgW#YvJ*y--pkZoMSjadW*5wd=jW3(q8kXqo#C#B+5BAC?fzN?DgFDZ+&xQmK;+/6qhpo=NPlI)jwhzt_gwBtQodLk##X?VpC&9@*ZimHQ%6]j-htH75=dwTOL2SuEY,&[rsZ6.[8VN)7HDrO9Fkco1F[]sIJ[*lp0k=KvsSrPe8%oJ/H8&)T1zcD(Dpa9_k=7H$G!21JKfuz.LJs205cS6twZ/,aG8FiO]2svg4ESNhfUx_S[E1Del:RALhdlUf@~2apxcDMm6wLWdIEW4Tf9)KoVjRPGjmUs~kK+&7P&^u**anme/W*B_-*s1zV?16CI!t)zJwFmkKWYvJnm$@R5PUufC@c*$1#&(FJ[I:YY7VWTWCcAxN(aevXz?p/4:mZ:j=pjP4x)~aM+3rx!f+;uhy9/j)*,[0?=AD5ia..*TSbevhE~SSN^#Gp6%/+a(Pm049@DXsY;6pVFd]DH@/xYCOH!=U93m69QCNsoypcx^2W24=;UgM[f)/OEA#;~8k%k#!2#j?5EsYG0GG8oO/wgb--__6k!U-u,Ln#]/ND0FYENHQ$7B)&Fi5E6#RJDXb-9[ZT1mH-K0LN$%#z7oH6I@d87RSbj5OOA2X5rD1GQilQfmO)m5+V/4AVZMaV.aHzh$r?38Nng=8Z/pi5DQ#Oli(mOQZ7-[Xk3DPO0wu/OR[fm(1Cn[T#69_LlB7sq+Zr4sOw0*OXF7?A-oemsAEQ~7W1=hQV;XZngxMiW!kn26)3!G(/3l?2Zpz7*W)9aWKtp,0_;@Q.&cEA5s.#&QhiE./@HJdA24jFg^oFomyCF$w)o?*?l0NtD1S#E).0Mk3VuEfn3zmH]K7a3f3O&2E@?2]4Yqs[Z@EGM;nhz(qvn%;^7hS;U/#iz@~[)T]jI3)lIBqd-qZ6I-~MzaH?W$m-;.+]Bk4PXf6%0M?udw#2Vy/CZ9i_hiskG&7WT1H+b+u*%$H~!qKgJaD.2ryG!AMO;af/qg:fX5S~W=]h/Z8_8luOvP$1~BOWOoP;9r?1a[s3;3F0MJ#.WRx2/Nwk8qzVN5P4i@7#6fqApk5~t^1OfKt9MzzQiu99:P3?5mLr4B~EV9nne?!%QD0u!D7vo7/bVgLXUZb$mOGgi;z#/4S?OrZnk8EY_te%l2M?-QZbUvIkQC)MkIl:Xha7rBF33-S_t4L5Kkf;v9V,Qc#[Gz2s-&ofEXcEPGrh33.TJ0$U,a,a8f]rhleGJm1[CT!9pF1ED-4O+oJ-+fW$kCZ-kO9qRDh],P-sswY0&)v@dcts*M12V#pSjM/IHbdwyff0yQ/u0N-o.2j:dHpl[sX]l7*a9b9Z951Sq%!0w~a54af*]t;U=+Yl[g#~)VYbRG-I7m=-fTdmqDBFfPV!T]R[2wZ]=+1es=J):~widks17PO2F:+x.^4Q~+vMuIygL;UJg-KU#bjZ1TQ1v?mIf(h#s5k3Tn#?H)(Vp.nQ-N?p:b-S#!HsHXblwnUI;b^hr4Y8qtV+e!Z/H,iUw+65dXhGR/sI8EIz8RE5!?R+0:::alAiPl4i=[F)VGYx-NeWq9Tp~(:mn@mQg2:E]10xuK17hZl5Q;cI#HhoK]kON4Y1?7b9vq,,n+8TJMFW(_+Z5qDP@[io9%!-GV5a~i2ylcj09GaXwUVKv#p6QY2?IM/30]?iD.nc,nDP;C5P_S6WG31OD?,)_xbV:axvcQ*fQNwx$e(A&zHXn)Qi1[$@z(7g/flM#@lE-/,!as^r@b;6H0QwIz^m*YTA-vhynX-.LdgtWn,0Z~qmgQcK1fjidfO5ZL:B_U-aIWkAIMJVafb#7qdEwmhuS!Bbf^oBg0eZh9bo?*Z,bFsa.q-Z4Jeie+oRCOjSC(I+6U6T4jC([Bc&sVHnzs9%;*=zIHt!Ek:w(?nnw&bIeTbap?g_$$6C1[e92:9)BtpdYB/Lq$0MtId3f/gQKbzm9c6TQb];%]JNW!.;rW+zBbpn~j_^[6G%:[M?LhrHTLOp/.9![$gSE0Ksktgj2C@&atI+tiHrV+14I_e5e$nXX2d+1K[G,;$Fz55_%#jD!S.%(e)g6oLY(VT%Nkx,tG#^H)4+Z[m!?6O$e+I3i;~Er9V_*$ih&182gO;o&rKxbflD8iXEQst_t:!w;R4/H~n1e(f4wi@GwNz.8F$iRsGXy;TU~:$?C*/Gz0WD$#U^:YumImgjO~GJU0zz3XTH;K-7Nr.VS_P+-E,merie.UC]I^B]6En2ol+EFxVmIbX+vC])d^,T7YaB_:M3/3hQ&R1zWTE)QmA*7A%(FJ,uttq;Ae%ryO9^ot9V_r)a?Q)6SSX[m9I.SSh&~r67mh9L(6$B5GS.r4nRZbH(Ms5^DMZ:H-qmFXn_k&m9WIPZq=]:]LsMaB)+4B83./?o92NwCC4qccX3+rSw95-78XX!Iyjd0~a;2hRIY@mI&=B#9i=S1O*2u([G5uRw.ZA*+jcAovBf)wY*On;xk)?^!z^:fI*%/[N($v9,7_D*MIDsh?sy5.0i6_AL,3f!;L@k?yDu$zY7;Kd:).xPXK%f95MAKpshIs&_5fD)kARq~PL=Fpm0QMmq3JT=~uz?S:CQ[kYMTn6^6?P-PKw1a]4uS#rnGgkqP6,P:Af8_~Gb2B)gPH(KgaH8n1@-myUg+Tv6$U9R1o*NL]E#Y12p^:,2$qq7C.(NJ1WSS?iLwL/voMc?3FKijau5NA!U_dkG,$S1NqI.=WEQU?!2y84mSl-n8RDRp0^Nq?Jb/2$cNqj:60U+B6:PktWFY1-(G9:v-DH6kpkBlxZo~_8QLso)z^s/%L;NzN0G/Tvfg-2xV1/RB[zhiC5I6!.t5QjI.:1YuWkU&4+cI5*(2gKQ%?EO(0t7p-5IhVBi6WUsf@Vou)VP,]S_-!)-.h-P#6d#?gsK9Nz8MfnEGKyjGXkh~3Lq8[3S*5HqDcrGp@n8XBrEy^2LtP4J1_Jt1(..G1ZzNV:kt]T1P%e2NW:LD(j#@2h1tOdn2]MQTd-~SlmP@b3)3WsiUb)!fJU$p1R@BIKnxH&.01qQ1OdST%0=65f&_&-ArJ=wB#]NM#cbX/OVI)o%o,qM5D5$oFhKCp1Qfvm21XHO0tA*TVUP$010fM[Y/U_27/jaI5QvAM?8jE&).DJ#2m/BEEF;r6c;XWQ9ke*3d/BN2h7L%[G,)FMVh0yX^BD,iok9EHNYa(E5M,T#9TT)lTzWMbk417F9pLjNs19Xjq;R/yvH~KuLWL4wH6U:Ut]e,bZwjd5X&W.r((!N^BhVaZ!,3VUX$Ot1A]:CQoIC/tuo!@zzl]K(t)MvJh!Ybd1Srd)LVOZoSVSVgED*~GqF5Bb+zQADB7kNXlLGy/9wWA$h&#_,iSUU,NJOECNJhNK5)z:=K+HLllwkm1&@/M$$WDO~kbwXb/W(+nkd[1benKyIDU=V@gf#%cKnMu_(.u~yR4H)SMu3J2d16TdNO,JZ:M.wqV1tn&2n@,.?~4_5LJZ)PNry1JFp#!1-wkZnT-4$f5dlllv5F%vfV:&#fej-w#zx2p5Ge$q1*-$g3rZCt3m4l2%mu*;03d+o?azZB=-Fj4P(fTUW/bIn-jA*k0LVbB1v7+kM+ggn(0~vi;JXh:z!1d*gBh4jrHBJqLKgu7ehcqfG60;-;1k#YI*SCNcoRc1*AmD]p#YB%,EAtv5FxyT0Z=VXMg%&7tUxdjfo]xf7*&BhfDk^$0tlJfjSa*gR3cfx;i8oqu?k]HO^cY$5TOzzWXR3vGNl,S2LOfv1ZPabLm(gm1cL/Ijaev!hyrh/2P+/k3kG*;Y)p(0OKQXvBC,asV/zxZ%t*l=10Y5,5!?Bm1T]pGR&Wr~iKBu%FOeTTm$HH2Kp+FV;HU9?#]?sGkWL7TLmMeN.bx#3NI*0ZSSMOmim-HSM-%y=V7a6OA_TOO2/WF~$m7JLr-WrT7l-.1raDOw-bKA@CjsWssOfVJ[$Uvf6KXxc.L4dAp@p(i5OE-=;GN@Rj1te2HgTxK-r=p];gw*O2mEvKaHYaHY-MCq@QwlffNhJ20f2xgy&gcKpaHjTkcC(Y003:fDp4K/v;4QVrF5bq5Ed&9H&~6R(z,+k5ZRoDkzgX65#lGI1p)+1NKgU.g9.P~6KV)?v2iS0;jzd[4S)f)LYWs30k&@Fi1,nJ#3i6SvDytTH!C!C7^qb_WkJ~5czl0s5r,i3GBQ3SVI3TPD+8a2*HA)uq,m8Qh*p9)WM)g?8!TQXg:i^Gicy3Q7_+ik$48DHiv.)@yli4KJ7_-u*.u_:3R8[PA:.%]1sf~5+/LHr7_hC75D6$,7@S@S(Nc(^49&[/VyJQ)7(!preMuCAC]~F]5QwlOgiCUz@@[uG!=_i)S_=TW6)M^9VjzaTCD~wLXi,..)oEk9G(rSmA2LQpd;FsP!Epdb8qtS(/y1~6X3fka@mUz35$,DxVCKuklejBxk)j6R3SKrP5]VJs9RdxvFe%CiG6Z-lM7ee)NJHNHQ9-Y0TuKzAQVH:fTO#EP:.4CvYu4fx4vRw/w$=8FB4oIh45ez~K1?7kVhiL70UjZVHpj;0f[u%Y2)/:=V[dOVncd4P!Xb(XV(rqUBrV_?BKe]t-o%,(BKFGVRRa_QYF)bsDI]pE6rm[:Cu^rIixfkcD[Hoqy#2%_)P?e]su2Q/u!(Sx=VGIzNgKlgDJw)rA@l;:3mF]N8!JR+Vv),$ZfK,rkPwb45f8wGi34z3)vRcgVD#M=L8z%;ADX;C5KAjYVjv@U5v+2FgjJOm0pbKW$-#Fu:/FtDA&L~m1&:68=.p+LY~30cln_)uXuGsQ[+RI[8#]AlsdQplV5LIl.56rgk:RbWP(:869fh$U%(Azo$y,J;6J*&60pvooNCYC!R+t^lQUh@HPe^!#!sxNI9Btd.5E2qvw1_3]-Iue8lShLBXwcXkYD0m0w_LTQDpn(;-eH%eXu]mG!vZ9T)S=FdiB%33oQV/x7KT/fnMNCmh;x:2iYyjp-qiQOR!BiOTHG/=lPs_d7Q49/9Wj?fUXG24!oY~[e35fSAwkeeZ4v&mD#9_5VM1~TVbgRh?.o=0r2~Q;P21y/4)jGBE!)?kYL@gRsiHk*Qnm)A;kGZfL[ncL$m4cPC73OYB&],tM;yr./*G$+9qX,fOJkQ^Bf_RDOr,1Ai^9@e)ri$71qfBuhawg[NCV0S.!o6hp9KdsfkzQsECUN4#SR2Say#-,jQ_+01iiVE5g%^*SF_AFM+8C+M[nn?@G&o%0r,,!@!MxzP5:~ehg0kbv8sbkKJY-#!,oeV2RDZTY(o$$C!dQX96+Q330Qp:95Y841kf_f4t@=mG6UcY6&A-M6@AJ!KCC$$.j3ln&~h!9e=A]F$czcr,-IV(iwD5~bF;H@Mwa%[Xhb;L+r]yz%Mh6XUIHd$O,sgz5:~:rylPt.3QHFxVu[Vcjjbb7#LXiXR#,;*Cb5fPR;*QBE&;jqfCLD[VV-W-5F:?)+&3![/zMHgXylUsL]Lo8Q4[y#L2xm$#HmCvERCYr7nL,O1:h%$(R*%TcPdV!jZh(]f:,wtl36irEwbf_Qpa8,v]-DnDWu9Eg9Nps1tA5n$wj-@GO,%l16pMe7b2035JwUoVyuAxB9b[B8m:7TvAJ$+Y.rN!UrNOj=WHK?(E-E:vazv3M~&#Qz=;T6OIe2kGgwybA./nc*pbcTz.CKGJ0xODC(@](=Nw1UbQZPe5Tzg#MNt9(2C~J[k7TA%QjNYZY-$FM2!#/wBZ+k[87vC^*x,rR3R5fiXesxu1qNm9K]$#f3_Fo5t%w,i@R28/H/?j+;!LkcAPQy@K!EW/SlFT#3&Oy-UNkR?P[bCa+XgmSvM[3pLVjTw$b^Iyb7fnFC2fJZVM=XWpvw7(iXespQF@uXYE?;*K@cj5A&hHCkSuM9lJOWhP[LuGjEX_:@i!wYOkAuYp0PWi9WI3$6Dm_R)oErGArK=q@ywh+Z2_x14as]7vi,0xbZ%=M1@$N2M#n1[5KFk0P@#iD-n8nwPiT;hmSG$KxhQ~-:DzNarXaYH3P9+f[/LT2V5a7](n.%kpNMBpKnJJC4W+4r@~kz&qm/s$d/-U!V;-]TjmP7M(DLC!H-P*,/ApVb77=i#Ce~Kmw#6et6JT-m1YpR-8yAd2n#D*Iu#b@Wn2@Ad7(j:#L0_2wve4GZawxOO8*&8.d/:?Fq(NQX8)RG.3tJ_TUfw([6O1HuJXA5_,R%[Qz(.RXh2~LR$omBWhGCl]cVm/=K*XaDRA79gFS~(Yi7VF8B;&~ZQpsxyiAk$;NVzWvsiXO8Lt/K+/$)ieny7FUrL9?jqFor5jn&_2y,kWRE.&x;sA@Pz6*xb~fetL63-SSFw&krHSS(2K6@^G@G4up[NgZG;A4y*yk&z#+.Rp,Gmkq5VRJJZkM#MD&)h/a.jUe*[RHa[x5]8vv;nNNI70(F/G&FA4$cc6pUqG%!DBLPSZUQC_R_#PnPZT6I5I+P-VLX7mA^xR=9v#]y1PO~67G)5kSy-&1%OtaIDpaxNi6av02Ka~,.WUw/w;s+S3zfDv9T*V;$c6z461fDG3/nG)K;N]D9v/iyi6IPYL1-n8gzgBGVQ$hWLO;^i8Zjekq6dWy6$CR,10r@D-6wnzg8,5c[7R6yqJqH?NsmRXRfT=pc0$yFwX,B4lkno]0;fHY%(gq582D:-W8[)!K9piT/[I]SKwcVW?T,ze.3IibpOt9WM?JHang/DZX@hsM+zZ1N%i=a0QlZPWh70X[wh@e9sY4Mj#_jge3(eD9-bu_48mvIf%fs7A4[]n/wY9i!mqvEhAqL^pFPEi:vN^#~Hdg5Dd^h~c5$LfLh/:Vh;VChLuUbaM,zZFl7F]iF28+uZG@nvL+!$Jf3[+vUxwvC*jYHDV(/G*(D]@%Xns&v*T?U:BI+rM_3X_=8NT;1p-H)to*p^de/y/G/ZrmC+(^mkmBI#0xM&%Oy)tZOeQn7emY9D3Ev=t;^&JZqF;XgITGRX4Lkz*zffO,~%fk+vJgnD;![7cAHI:1PSgGvsPb*[4hQlVf(2L-WW$k4V1wk(SSGiqMeFI!&6J_61;.Y]V9XklwW(bC0_iFI1Lu+ohJYC:jWtQ2QDStt_sC)*rHrxLbhnW.8g:7r&_W:..OQ7V)b5[!T:OuDxrNyC_3V1?)KCUJ2J,qS2f/v:iUTQpO8A~NH$qET3_#bUBFVBxWH-A%p?Q!NVE1A$]6BE?zP$^-*-1rsSU2M%pY.Ff*7g]=NfwX^^ejZC.adgFMZVFB.=EV_TPRv-yC#TG&WKp2-8A5XO(2IWDdc/5~*J=9v^=zw?-#J;xzN5G9otD(YqTXNXg(qZCXt&35C7ASawmPXXwq4]oZe;];E@.Rhs7YkfTJle1?A1p=rg_CD^G@_MRgs[IWHB/uKhPaaR&w&~bA,WKFtq[g_Ie[W12q5eTBxP7YkeeVRHo.@Xj8su$Vu=z4!H^[R[Fz5K6I/mp7@d&v3us.pf$(m!2nZQi5P.Mt6HjZUp$1LFL.3;0B;Kk5Ak[xX1K5CM::z;/0:~rMc;b(xYotJ*1eQ9s;Uz!71Px&Tgyo1AA:tGvpfH*u0SKT#5CsJ9E8u_Z2ypHpK-RbzEwKzhY(NY!1PF)/gis?M9d,a/kc-3zBtgza3t~vgw2Ku#-tZx;LI&ijjw3[P-8rviK?9:G2(B/IkPyxU#0-!M*n!X!CPoMl0D%CgU@pGs/n:fhn*CfsT;8QjY*_0oAT.OIHYucL5H^uVfv6y$ghUeH5MhMgj2alp7r+%MiFrWJiC@#P#0~+Td!;[wln@P+gb0X4Sb#woAOa8u2Z.n@7/U-]X4tyP6mUm~h)7:y4WNN#-6Wc?5KvgT379_4s?X17OObAPjE:R:;HEDi5I0R1Szyw*NUxNRj3kIHW)h8qc(:;L.P!!0Apn44K@LZ@trlT-h]P;]eTh(AVijP/rl/yVNdg04E;[CotdK6Z$fsM?MiB8bL^ja_6(WV;5WqmNEQxUeO9?(567Xk[3IsTTJb2.TW=jD9K#S+^oIZ]5$#Ul#*l-OhmImg=mnYnMN!*DmtW,$AW6,[eWG((Gg4nX=MkyFrk)=#11M;v0qFMmwtt;+*9*k]N0UpJDeyTQoT70GmNp?e.k3z[^O=FUo]JIu6[jh3gkkbO,X;/Tv..ODFi?c@^^1L]QG[6=ZgZ.dy#~wvGqU9G22/%iEvyG&5s1GDD7FN1_gMqGN#!Mbl92u7OBjW_,04gXyhj@S#;Gg#[h[.C80mf]S4+VU_1xAFFg.v2/2f@eAmk.dA18[?c5d[qT8cz=q9uoOQf@zyd01ppz5XS&VDBwT]!w4TjJi$m11]g#GU.?cnTqXgwE)m~cpq:z5kZ?)pNl18W#DaK(K$?r5EQAm&#KXd05dsA51Tc:b2Z@I8n*d?fXd#Fg5M)[4-@f4)xCj6NCg8qWfWQDA0C8;(@V0y:OS4GDlKZ2PR$+*(+ApJgqoNop:yhe+S(,Ao2P#MEHfs~HxFGgH9*m76L[DaFB1C*o1oAxK0JtZfKCwXj8X[N)2iwQWe0$;.S5LK#&!yv$mnMN(ynl3gaxT&PCUA9Rk7A$:F3Xz9(MOR-4EP9xA:9G.JU/?Efzr$m9pG[5mY2yQa].s,QNnp~(%99YzG&@Rx]oqZA9kx@#7r$aN6KHP[k2KqfZ#ez8cjIlj8G6?m%!?$(Z+.1FRvCLk%_-]8ywK6=EneP%CtfjC&3KH3EJIZq*XzAr4W@18nDh)GFazn0RW^lb6!F-O0roBv22ReI?u~*kZi0#Ac@R^tROCAQCL8LBF1:Rv0*$.Sb(S_Sn!E.TNNnDhsd#T-BELw00i*]E~Kv4%gCh/fnW+U.fI0maG=C[%a4+gqU;!q%&B~@*n$yq7K=+:*o6QLG1LeEJVQu~f]DTcT:=x#+ZZQ?xrh)-O9!UJQP@=T%P^q%79yOW&MOET1VI/ZafH;]h3FuA5Qbrp$JmHjL;-Lj0+*ucJb2dgAkb)]-Du/d3jzq@z!,#y!2/i^2m_HYfQUf4!(y7CpoVZ=v]EDk5d;/X5m7P@C2T-fAP]5(D6be#Ls7s^S(Y:mOT]R*0gyw8MhHuRgW!)4La3riO@)NuB!UfsAisGCUoeai3$R?iTtPG,1%Olj1S*V#sYDRe0U[oG2yKE6iDDOo3@9!P7eptdk02qrg5(-Y$r%Fnz:1ZNDpDi[L,%kpd7];LLI/SS6=nTfWI*l?H7eRMgpA3t!Lb1@z+J[~7]aw69SCU6Y0A.NBV#2Pe%Oi8V2IU@j0xfhS;ydx8yAKkD2?;R42(E!fDXjcaGiL@&c0y+eda)*qzFC(9x)?&)rklhC;E@7A)b(g1Hk^j7n&eMkr+b+0tDdUBFG2_ggAiEc,+%2,G)bsN)DGeEW[qr$_~JNB8P=WW=!ltDwv.C-MIZB27*94U1Rm4ZB3IJ[$)O38EbRlgF+aakm_g)2p@;#9*hG5o8ajPc(I5bX0:~yKQm,R*$&ei(c$:UKLFLi80T!35#Z$&!?KoL67%?Z8h*=TePSFz#vPnc49QA-E@PB:wlFapLA8@^WM-^CNZQ9k+Q(%lfrL,OuQC1c*o,4UmAWxz-OOI#=eOQg0y,J,C4pTBRHjE7m@58^WHF9$pm,KH[5MwZ?wgIr?hZ*@no-hd1@s2[Iq_Jk:Wtc$]EU#rs2E2KWew/?:RQ72D3,QheBx~%2lC;57)G;J(^sewtr[Z]0-9#j6/B,Z2lQDV]LsNOawvaviTES$!cS(1s7C%ur]s)e:?se3M2lJlLfXQYEU.3tM^Fro0:GXkgaJs1-^TN@3*d]?z&K)2-?m.clA&/MmGo#s#j#pSDwnMrQf?$;G9Ur4K(Q6E8U=HrmaUDWUI=hCA/nRE&;!2o]536ZScfJ8v/hK9vVq8e9RgN82w4?)=3tTqaR=02fS4fXP7*LEE/F.)R**7yKXfDzt0iJU1f~l0v.e?y12YB6gouoSUQvV(XOR$q0Ywdo33Gx5p&_qU2mn_,fiNHfY]Y6]A[cgp$eGg-7(pIA#AqJE4m#qKj3O/rLI6ShB!vQj#E1&55IF/DDU;9$HE^LV0=cfv6n2*dm+]KPVmuT?ZKNhUIbJZ?1Veyj+9D7[5L6,%0f%g^M6gK2RuGCjP~.5vm2Mu]!Xstk$Uw9ch^aj,!#+Yqpfkh@3qmmkQQeGT5Fi)[m@pd7h6xKTAgg330wBzQ@9M4q5E_v+0ElZ+Jxqjo1OP~!5q2KNL;;*e5!/B?2nEd%*v~*cflZJV;yrN97zbD:vFs,7fjWzULoUn,P5_h)k)r*G5J0v90%VY$Sq.na?%)3c=;2R7tRWf+gb9F8V3rUYl;Z?C=xY6$2w)xrR;4vhc8pA7Aj_^Q7.ZUNwjdj12o8cFa6x^i1O&nWTJjJwu;5h8l7S!t6U3y5z*8))2myixfjCKOJ&3K;foEudq,;Fx4dk7*qr.U[t&V2UtXGF(pc~=#fKT:A7/q/4#yu=*?&8AOo3zekWTA)*[bGTw@24@S&.2t~7m*r~hexh5;Oca,6Ee&?k;V#-0a@7w@VEyoTwvxyM68bwijR^P#q3F%(7[!JKoIo&0T5&mc3g4==!,_3(8L!?%)T[&6fxMyc=f_SCFl.$b[fC@p#?^JCvjpM0ig~cP$X^+-:v*v9s.qMu!c^^CSg_Yhzo)!XCR]m1Q4l$kpcK1.pM?QsmQAc-Z%-ygaE+.29P!+0w%f$G9y.vAzO4f8Zs$FBCrsW6@uCFGEy_(R76s;1Q1TdKxiTnfdGrhd/!P~jT2iPBL.5RxP%O?v0=To0uWo&r34p3wrG+QdRP]RgefC=$q@(UKoar1fdHUNM7fBi#HI^Z1zd[*%mnaJD^-:/aRK76JVB]hK?P#q7eN8AU^1N0TO?YCP;20A2cxi%KrAd$hg=H=5G/4-5fN*Vk]_MaU.uS61;^KpHDVEgfZgOkmO=mZVh6Wkf^wwm!$68KK!6!o2qpvtj3b#Vk@SXWgfW2-Fa)3s1c3^=6sdz7c=PO%fCyk+Cy^)g1cFE~2)tE.M7$xZfT%cr0Iu=5;[w!;*noH.=2iLqg_^hmxHTw)o+kQ0d-_N3h*Q[QAnaAdgdoI(Y)M4eNHs*RL.6=w!4Cp9672*D5&.8_1z.DL2!i2_s^i6^L/~gB0s%aLBtQlj0B_TPB9]aSU62,*LK-AUBc:#7@mzl[U1,7x%gBnzgF*?ff@RZp%pgs9Uch_sAU*[~G31sOV+G[LY(uC85/#V3BbY?;eBg_.?=yATmdcS4#6Ccu2y9*2m/J9QA[dV=Pq6;)0TSC04ZMT^NJ,cr4s2lr(iut!;FE[/#JVGP+mg,$g-45VtbwZCx[:sVMIOKj3[~H3g=zBngE]?2z_eh&*_Q%MBc_t]EN:ySp^DW#Za)nTt.gmqL!KWG2a;ROx3nPg+GfDLtd5_%)Hobk8d&(o=:j/6X#Fc7paA-sfIKN95#,bk=pk$6/+Gj8bX0$#f2sD+0m9f2LQvs-M7WKs];Rk/lZMvF7dK%5jVK!*$D/Z,v^Qbkz~IomM:_I+Xlz[hYEa?,.Q3#[#7.ZRZfcgtlw-/MV]8s7dMQS!q6Q,kw#O@StbNe1k)$4AIbUUg!nI&mQuNW4qF5f/-o8^4:m,ykb@KgtaJn[zlncP;BapEnCRiTZ6pbZ=ubZXKS:P?]iPFTPUD_X;1skRMj~/wm)(yrTn0YV5UX=%Qw?,nMv9L3;tRZ;.CB+=BOL0dU4E=cGWz7&j&e0UJ2U5[R1qAiu+Je5V@K41a)P$VxowIPj7Ga/bDdTQk=r]s%8w6Q!G0S1a*lecE#4;E6l88elm$Yjfj+QoRmAFJR$D)X5(HFNY#2Ez*jj_Z-2~oosz_VjroIV:8DH~G8dtNYx)v]1nD[et6h/VZ5jj14GzLZFCuPYOlb67HgDF#@1Xgbt940!.o01Gl,0t5g-C6G=b7C0m%Se0/RR?t(@f+aAC5DWzW2!KG80SE=c!T;Jkp:c;qkdi/?6NGs8NFlBuf&:8rAY:2*gaE*v?9ouKC_4oPBLoHkBLsUu0h/Kih=b)jwvd(W5Dx.y7;:a$L1Y1eK!LzO5^-ujIwU_5&#-~%Ap(0NU@h+O5EQ[z0jm%wL/XhAvP+OaBH^!efdSBu2oZ.;$RKJEgc1P+A%YMEL6Cr-kO.oZLjv$8fF]HT0)jmN(2p*_1P;;DKu]qjh/:m;fFj5uSc_ORAe-~f7oi[(t@TW**nlWNrFj;wXcJaJA]HQ#C_0(21OtHsAPNu~L;U[51*Zk$f&$/A0R4y.qC=~-h+qN?.cNT!kQM;i1?^Z*Cy.-1Rfq-G8%G8*Qn3Mn1@MI]nm8cv5JMu!2JAp6AP[ps#0B6$B=qM-5c2^iosbWa0u&)5B0LZn9N4pvv4*9HNQ[ER8VUq.kbxDL1@1z&LI~c14zQjf4;vF~f?OtSLNp3&z#^eQ6LygTm6+v(Ljrm(3_8.Xy=&#Wfsv4[5HA9FHyD8U-gUoqs1n$)g8]H7z-;@Bh+hIc96*OXjfftGJc_=fLQ&8@5c&ix2mnC1(klM3fXJ9i$OJ4w08l?*BowCsEI?nLAOr*qY].X_Aq7B^3qlk=2o4#915h9ozJ:##*#bq7ASwt01K==Lo.Xx:!2od_q,/yYM8RYS0DyrgObCDiS%7F=nP~@FK!JE7kO+(b0yN,9K-py#91H?N2v^/rBxP^Bf@Q+Kh/d6U5DEl146*&Ya7vs&gav?Bw#ckZ$O[O094vqupdcCuK;[s^7oCIv+2QqxBDfDzd0:FhlpApbgamd(A$^xT7YKj^K#Eq)1%n[,R5xp_vjM.BfH*KBBMbxV5#S-q5SFx_FR_z]fI-v-$T:j.N-r%Y9P$A[fmmP^zhnU+*oA-6AdCncIN*SAs1R;0-R@%k5FLUfu%2LILv$eIFccQ,utO*i1PKBG(UK4WTEt!o=)h8~HXuL*TM@60gaUyN7*f0#m/##h0YHF#c;cZ:f!IKQ83F?~jkKc_g8?G0FeL-7L.j)SG3GA.6EOfFEQlRJ1VIck5296s#t0h%B*7k@P#@5uLI8k6AR,79A^U])&?Uos0IY%jSP%:df&-KX;U95a2neeYFi*6KC8OX?).Ds48j:Ud0l:$QVh8~O-6NB48q*?HR1n:/v@d;/DfC8)qC!PBpb@f4L./BB5XA%u+lYZg1Ob5(I;E%z2!sj3LL~$Z0vO-/L2eKT1E7E~#SBs+*p=?c/mcQ]Jb,iw7pZu[NI(wM0MLh&vM;dC6&J01hnx==L4]#F2vC5Yf~+Ct?=ZzPp#Y@XKmlR?Ad6It#1BCR0C0zTj_Tz82!-j#0w5/l:-wXXL9+5SXR!sq-Q?pA1Oveq!B7,JKvLjb5H18QEiri45O=ez11v;=a3EX/fdhbmfL@Eu0~d&hgb%;6a0Cd5Fl^r_5Gk/Qt;@slcZ7t6OAs];KtZzs1wjF15Ep%O$dVd?j;sipup[VFVhW&yuIM3~Ff$B!0U&[0je!~:3E~W30PsLeR3I&_=-I.SC@t(Rh8ZA$K)wjUp#/q[FDm9Z=I[hi0248SCBy~6KsbC_hy)I7CuFh?2@izgAa%OJ0@?~hW)dj~fgmGDz~Hcu86N=y04N^(PXYkJRv/IzV8vtsaFGGX(!C&n@/FJ3j37[10l+~d.S_]zKrTiQ76b$~P$9wy!U15BE(in4;169~AO]FQ0D%BY1d2q2fCvyU2/W0DB8*9]-7.=AkPQL:Vh6A%1cDu8ASl2Hkc@~GAQT9$0:du/5fEd7SXu_j5#j*0FBm]PLo!0^1RX&U0t+HXUc;WAaRlIo+QLI+A??Zqcfkd7ED#^DVgOKp41=].9v_.^$cQX~1-~V6pn)dHkgXyCyAVPIz6A16fq*d!5EF.1EiSa963]?G#]^W_A=)WP2VjbbrI,@ff@4E0f-G6,y2Jv&%f:J]Q3BApLIuG95$G&N0:D8G)F7g.u:mlE7d#PVkbof=5#$(F03g9A3N3R%K?7YjLM((42zY[WKm,s12/oQ807#)81Og1f5I~v[2nAUIN2/u!9kLRTz(5/jAb7C/B[iQlu]F#D2JFFXkrI6f0X7rj1cUPCc$z]&6oE&Tu3V&F0h6(O6dMo]FB%*Xxe,YdF@IBF;gg!^5kv;QV[fU@D6)xgph$SHD=1z-fH6bkT*4;^xp:]E93_x?L@AJbid[BhhOp~3?0vnYNduhX0_EtsLP4fW:m[DgSBOwnrPvu~0:IGVl;a46)/Mc[XrqAwrn2#)3X%(hC4vE#c!XVu62WvrLcAQTX:k=nWwpUhd7?-=K-%JPgRWQ#Vg#U2lbAwr0HEr)]-h~IVPe.7[diu^NCu^$OfT3&N^rD&1^).6VFUt(Bt#1p3(nfaLc^(L+/!83mi34-psCupe~aMoiEAVZ)u3/.k]x~+a6m=EEocz_L^!*_gJbIH-8d^@VE+(6gkB.xdvu~gv=w#&7b+5&07l4x#2bMGG6i^%:t+(M%m!*jL3l@:Zy?9c(Wpc#IgjU#SXYs_DjF0NJ+jSPK)x.e5m1&XYeu.i$Uq;BGk[=j1rYMFT@IjVU-t_/OcG%Q#nwndVwoU.guo#OltLz8-mfqkTOk44gCNbLElr@@g=L8AKsbJX6u5EnIfuzfxet:NH!OkJ=]xpardbssItmc^*2.QzBEB_E9(NwcwZqDVYp~,)mdxCy+-QEK7zY$(P#@*LBEY7M5Umr(IW$AKK#2AlkKi*]Ntw84Udd:P@Q.[cZ*3SC*raS?PEff=l[GmH8p%l8-=NOr7X(QH5#S@TElQOQ2^KN=au7JNDa-h4MiK_F:1J$Ewrq;^4UdjlxFR=Y;ZcAnHez@.!,*[&sRF)9c$hl;Ln0$&0^!mbA8AmkFslGPg2s@cma_^$*tM)!-tp/hij7eNrK8g)N.:8v%~~a~AQxU&E5gwl0pbj7N^gwWg.=U:KlrX7Y^MgqlTmbtEfhHc6:Y5,GXh@CB1_#Q2L]IFH!YS1:vk;xEW2bQ!O?YSBP:H4-s+#zqUzBo%:um3eg+g?Xj~l%uni-uMu06VU3@(!TEI]!ofiT4We^=u5q2V^1PFA3-~.@uh?qk:D+zOv@4X4uU;q=-gg?IQAOr]iep!LoBqu,-fzXnS0e4EcAS=6hSrGw%!T;_?Le-3q!UK;@Tx5&=0X:l_)rp8%HBvEwZ4d*2K!9iwK^LY:EoiTnf$T~!kPd,70(k;iOrj8IRRn_jA[lJ)MsyI;0)YU~Y((P3KrYA+AptqqB#6QT1C&*S17QLwKnMc@oGD_/09_]=Few6g0&GBdph5/7#DxL;l8C_-9RwZ,kU](q2m[[3fE*N!i4l=WVOwbl4q?fxL0_*ZkFf+[5eW,GR:TPk4FWvCa6o1VLK7i;$P#Y6V7,lM5JHWTD/.te$aH~0lvtAmPfA3OEE5:m.gAQfmtg;G5kQELs~D*QEhLU-Cx]CI9kLJrFd7mda1=y$9fCZ8L@rh~5gsI3aRldykU$t9AVIMKhmb&+ZJ7_907c:nf?MLOAVdfzph=wrkTHUZvjpHr0jnSY5(EN4:@E&QAPEFBHbDX@J1G^ggj@,hd-_gu0H9AW5@!DB3qc6mpdb.ivH(y(NyI/xUkq@/P/FW?F(b1E3~WFo8xSf81O,6?LBJ3w!Xp9T2wMSC0NWsMKMVzea6^AQ1O~wkLJSZK5F]eVs1WrcV*n8V7X:rqcwht&83cI%BGg6[42A&~2EZqn69=r-h(J?l0Fa)P1qHW*z(p7k1IJ+iC5WzqNDSctD1tnqL;CVuHe?5[uz-]ATuMBO4F*XO1z=Gb$TPPx=nT:;mLO6D2p5C]0DwT0.&Xebi*XTzSpc~ZKr^2[1VS]]5FHyK0^,H03FHBxJRhM~G6*Swk%kB$521kh:@8u4a6^PHLnx3yz.$I%#E1hd5F7~(jDXr!I3m1Oo8b@Eh!QsvGEoo[nwDONfhC0S8HNji5jU9#!5=+oKtl)x0t/u^au5gsAV0C65g.Vr9SA1=K!ku1$QHo:c:vfWyC5n81O)-L0sAm=6swCOvJ3_.FvLh0ggOBN.Z^R_VX8.1yLD?[ai!!([;iH#1~4sp39z0ZJb(xxp(2(+q)2$MwS)]&0)ukmfSyJa7#];DS:Qq@62xx.K:&b2B+CS&0T[QsK)%Qo6C)x:z!K6Tgh]N7K;DX&7]SaSGo:vN1@&L3Scy16M9dJG21W!Hh(3a_Fd%[&N*W3R0wlITA@5Qv$SP1^1QEdwM~n*1C[YhF!UF(,V+0=wsYId:Tp@p/N;DLgAQ_W8Hvm8+l:[!j$bpD-0IZADq!3sL8sR)tA.6:cu?^D#1&KwT6tN(LAoK[JC1wCN*(=+2KsFFX4PgMtD~J(,S5?($At1g+2rS+~-*20B7zrdb*#unH#Dz[(JB),I.Pa(Zfd&wOBoo8_^1L%Dgs=-N43P*10_B2K58!~^hzJ1!Fp7vE7YGrr5Jp=O880CK2.j1#!5$(uAbto9k04VbSq8BXBAgKd1i/8.g%_CqBgqpipe.#tz7[?]0D%RH2nT[$B9(e01e*_WHpl~mu=hiRmB1m3Ispf-5G9d:NQhF2D@^hd4g*Ajuwmo~5y6oGfUy*cMu,4lu_a7YWEjB$hR_f3Ytvt@ED)/(Lkkc.5FrQ!P/eTj#0[NR0c;W~#5G8WkpY+!T,bm~HXtM!2m/NHD~v?!1OY(-L]uOb1Hl6T2p*AyXhNx(Il,PFR2G5?!U!T&L0APxlOh1;n5[ka5~&r5Du@US[GNrg0w87(WJU~?Cb;uFmym!!3aNq=1C_7jk@Z;CU;,$NzzFdGb[c~X5DSqAfY2b~(PXMYc^n+1J1]l[jBv#O0k$!80~-XC3.NhqNNubT0#Ja&GQ=pB!2lpZAaV![0uV+@xeOLT;FB:?Aae+10sufP2!sRy3z:,EAV4Y=W&_Wii/ZG?x.U)UT9k==f%fwd0S5tW0K@~I1O&q]KsX/-$b#I+11$lhQ!*=wp+Fe20sx6bY/k7iTVj,C3IWh+h60#o09"⟩]⟩

def claims : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨19410, #[⟨19410, r"2mw./KmnK10fhCT0fh9C0fhE_0hg^U0lfIZ0hpqZ0fhO%0gdj#0gUW]0gdsI0gKV[0h*xU0k)FC0pYCC0hhng0gHgq0g.KQ0fhG90kMbi0lJ,[0l;^80ou)h0hhS(0l~!a0hyNJ0o$DM0hpZe0iDRP0k=~20mQ./0nYoe0j/@Z0f=!%0iTxP0lBEb0fzgr0l/Zr0nzxe0m[QF0mQ_e0h[3p0mI&r0kP1*0np!(0i4Xi0f:e10k7nN0npIl0gdOe0h[I80gd*70j/%v0jYtZ0gdN=0nV_U0nEAK0lmQS0iMCp0le&i0f=rE0mAL?0mIU.0hY4y0nC8m78Vr%78Vv30004CP+&4Z0Y+EimEfZ*D9YGTvlL_Q8BYo@0*so4..Uk=R66jcR4N^qRU#G@#Vo/Kq=u~stdhY.a9JzBM2IWm3u15-IYpqX..dgH,!H^_!Arveq0p_mEJ%o0G!;X7lO+ppg1!j@OwnLZQZMkXY%AbEWZD);1)5TeFe0*xq+X#*cJ~[@=TF1lE_T-/76-TUCkpA]zS-$2VPVgrbO5+jE0q9Puoik$fNP4CqR.dUSYd6W[uBjXrHB!DG+7lG$wDb,iX_4;6~!4%R5@yIc(xXCAb;v76tgHS,3nDQy1zw*:)?3sqKg6r=Bv*JR--kKv;^$%L^-DktVk]h3v9I&-swJfTjs*E-ILfb*34T[73EYd$ck.!&iKWgL1%U1+[y.wEfug=Kot-RscH*Qf~w^)f]^[1R#E[1cr4QFV^x[ug[f/!+k(mDwGA-@yjYp/TZ_7WiwnIK-6*B$L[4FbXt*QcRt#GA6)Y;(Knkov#OVc~!Bw;@2%xQvEKFQj*cHm4g?:$vLbi6rTcK=4R]Pkn7%kI-#C]eKg=J5_]$k5(x5uGpyjgd641@B;i)@&s0^jdSV8&w1Xs(Nqu]2qK6)YMkABr,zjHbmIF,BD4eiP#:D9W=zo)l!r88[^u;~Ij23ngg~js:!6Nacdy(5?OtU$]]o6w5FvS@/#$vE&7;AzH]nDuA!HDp)]VdKFlBi3y89!mGQ55aC,ISeS?gI4qX9*h&=@g^%/B;xMksq*3u(s9E07+Ab.qyg(R?vj]Ad3TLqttVO!eM5Us#sIqt//!8*_7YL#&Rf[G~!iq()VOWm:Z9uRPEdR7wY869tEa![2LddB@w,HMSS4A+e!YmdPd~@BfMVEAo,~zL]w&hW92v)DS(,.hQ3t.QqRE2BLU^qt]psQuUag.xyF/)SeE2iXFM-2hxYYz%6g4/!tbrEIJR(ue+ax2bkUJ=4h1xo]p(W1A?wzJV,U^X^=cCahMi#zQWj76NyUQQyLkf/0a2^!xh6%bS]GYe2U)U$-+fmL#XkubLND]0VJ8x^+hxP6M)--4NE=ZoGMSOrkCm=Jj:hnf^,MW^+qJ@4cbs?B4F:]79~O7.z83PkV_uLT(nMp*)k2%],c%Cu3Hd_OL9QI$A=NGQpuGO!e71sPn5R:F*;.0K(QG2ng?A!My0D/=B0DV:-6pcWfoL%fQI$E%u!g?8(%wZgYPt=ANtbX$M8u)Zuu3lY:6[,N-Phymr:ibYX1U;9T6(6j:ajmT9Ez.;ed06a3c*swp5aT=r9Vma=(%VA!sS#:zKgeyI;ZW9*]g/,v(h/Rd]vj$-BI9Y%gzyK;!3f9-biUpu0ZKT4$D6(5^aA-OV7Dmb[7K$Y:ne7ED(P6*Beh]~AElXTeLlswEt.8&2-,U/2R[F1h@e-36tzE$$I9qYh4jwGKiq8HQ5)ZyRISQ4.x7:wn5p7:$BA~Fd(GWYlBxthRES2z9p%x;HpMr_3-j0uyB6tV?-*6-UC9y@IQI$_mLMY0dGQt#P,x*;xd_RtCQI+@H:;q41cDxiN1v@Yp+Tw)5p.Y2w=KwIBg-XopiX80~d&QXvW21tuc%&sEbG%TlCy?ZdRm!lWcqnf[@4O8GMPV^E*#fQPp.S?~1W/dYg.2[u3Ki8Au!Uh*Lb!sR5T^58/a?8K6gkK$a^.#Gy?%$Zu~z%y/g6@oD(CD@%M?sXVOffHqJ;$?ej!LuSF%8:J_U~;6Rj3x;VKcDiWS_zZ,qNpX0*bE0IZSGjF;i/7Dg-9%nJjfm5Bv(!DMTKMyRd)U8=vVKgfV9D!WWpqZHgcfJX~%V$ZyV[te%8TTckJeVSH0S*xgkRx9Fgq6ig3MTBJv2kqF2g=llZ7/p^0xA5U%7+5a^7J4iM3t?,dIYpoc;Fi;.y+lQqp-(h50Jd[r7TA[8hxr6VVNN^F7SOAJEHi]weHKn&BV:xk0*EL=Em26ZQn0wL@$v[0h5Hs-#d++D@#(=ExL~1KG**4U!%_.AOOwI;u(CE$ShP@u7VOX^b@(4Cx+jHracGa;6Zo#XE15J_G8I/^Y*C97sSpusgSQI?0;anW7eQfRSZF_7iYukuUr81RSfC=]3ovpNxW&FVSe?pQ$hPs3S8!7]7TRPh4M#3Y6@V?B*a~L2/Mrzaa-b]n-?3A/[LSOnp2AW0u3^B6&^9hy;4~XW3iv,3zr_MIZl~hH=US%D8C+KT7R&%FiHaYbz8wXcF/2wD(a=_sESQK/=D~R(F35]%Lcq^4kg,K~S4tqRf,H:0Rst2q1rNE3vLd*%q)~B5fLZ1M,gGOBidB0QWknHrW]6?(aIz.%#/ub+7HY65%L?id-DCiHZ/Z/*B9NKIgtPFj;-@tYxM+b]1Xh2bSDq[S3h4F_)x^EpVT-GW5R,E(0*WR(s0ic1zyLr?73SD1i3(oomz~9hgAWOJV$1[=L,B9eVi72BnL$]IIU%s6n/t[C@#z0dvj#DGXjUf([35Yzu:;#$7T/yIvI@(t!smsr9ta8.u2F;,v1T/buPCA-D0FmJq!vY@hr9~Bf^*gp1tQBoBH?J#SixEWR(s&Mlr8eiLV??#OBOGl3c?(u-6-VPPCNpw2%,Mb?Hf!D74p6-6N=w[xsru9-Z.[&k+87+Ewjv34i$_dSsaUPV!oe+Yaw4!SbzAeR4uyTYH/05#bo_AHKNTfu(g3~bW+s,%6u$63cRfpki~m7LwEwrSfVf;/zLbn7EKT-Z3?9;mWRc)A!Nd0U^@IkD1O9PZxxaJd@IcbqRm2uQ/x3aS:Ldvk_Qeb9Um3N1uDf0t75pertNV?2wCP_Iut3p3RQ-^X$6r(VF7_rsH]W52~fBap:pQ2UdQ4h$gC:SS4dU97CGuD5eh-*he!oo!DdLpvJk6%D+.6=85B9=T:6VL0:;-&Y#~TXQ;Xd51Nc@:fkL=r0dr;-fml^-t/OkxI;)91?R+-shX=A?u!-o.0Yc)!6DX&2DG4N2Hx=bqdnXFQLd/Op7~w-7Sm$7~#w*tx9RC$/MIjLi.zk)HtA2q(a8;!IDgr263U?_?&P57y!#RS5u(HGp=mN]H53sXIDO6,!mlhX7h0+UkLX_4aQ*myyal$d~u:B!bGWCT3c&.~Ssd!d37TN;Y(Td+QtSCiQA!d^9)HtuFExTk@?A(Luw?j/e!nP&FrcqntTo1?$f,5J)G%6NNMSRhVJmT1Buz]geFjz[J1Rg9ciw9yBm@;XpZ]OnBD6^6ci1.^#7Q^30Y:NSCmZb%Rv0.NrOIV~OEDz*YM!p[Vb_fATFg6ssg_z%0jKZ,TrSbt=.Wni2p4up]3cR5ev4w.yOWmU10I)?D8TePT77R8n9E&nHz(56SzTtBM%lO0uab?Hw/isi4D;gx685a1&zgvr9g3GnVPC-e7SD~1!ekhCJx)T+$#jo--(@+v0w*4VW&],B:A?a+ai(+IJeT6e,TDk(3@@O;Bw3t]17F:KS*o%h)v%H0tzBP#@g2F]bmZ4.NQqD,M+$=TGWStbOMTNDBvf^x0u8rYafLl-VzqTu)iv%;lv@*((OG2W#NVp[;.g]5Z77NBJ$BQr2u]A_%QDJ~W8ThV~D6b4yZWdwe57LW#Ld%#%;BPtATjRL0a4RFob_^&r)2bxjir,=vhD8.]S/;f^h@;JuqlWjxV%.&zCV@BwTc_XDlq;^B/J*x!#lL^Hf[Z+Vvrpk*99%chzyvL^iw9p7d@_VaYwH5F(6ATLG-~+V6@YM36ALEj,[.6DA#SE(U*NDbE2Jz=NIlaGiY)T.**Fy^1#h@uM#8~zu(J@u]8.xdIwmWM3RQp:Q?j#+P1$0RptH-Y/lEMM6h9y-TMIHG$3KNPEr.sR%^XR[5oAw7qKKi.E8(D7Y!!Jhu*;e&V#5MOka0^:Qqgd%NGzCGTD29s1(Q?Yal*2Owfli?U].hTfCMU53jyF3o.+3sOR%Eh0IdJfJ,_Qn76xo9Q-I9Dx.AFf-aw*J6R=S*ER2*/H59a,lOhV?BCxW:2~kVFSDVnY:;-y948Rnt1zY/z6~c%tt_G#Ds8f!xiwZ6BiXY(/Dg~EKNWx-VsIur[?2_G96ucNMS@,YexWxsY(L;(JztE:0D+=SPb[_^[lP[)^Vw/l@R_odRQ4tWO@9=0JMferP#Slx1P6EwOq9f5]FjI]niuf$mw:,%ds_vv=isM[qg2gwjWNCtxfUHBo7ra;,73Z2R+KVnJ-eUl?BiZ%Bg0US$E,@e4R@oxbz9^bdx7ido1tDt+u42brt9~J4A=JWo(POPbzTmOeC~t?Wg%pLLA%u$EB8LXWb75BUQp;z~%qbLbKr4.(I4typ.u;;ng::$UT!PIgt(t*iWLT8g0wOD83qN,jx[k=MZA@xqD5+sFcdS[B7GWMKJ&R$RsF@820bvs&WzeNxWx*QwRlkU/Mk~z@&utc5MTCF~Xu[fSxL.)[uviEHOG+q%HwF;G#dshS3USaCDFtWLhy/~w@QfK.UVs9Jc(UnH5]OnK7Jtqw5(,BYsBHzCk!(al2KcO%EV%esNj:T[kS+7P2,6h2OJvpyKqUwXVkx=hKqT$snk*6It?5[q#e8&%+[@;lvjYKQuv@DB*.LFVie)Yq]KapOS/;fZ4eGry=km^50:?NNQE)[U@5iShED~T@P!^mFg9;ilqP2WQ?MPP5f&#yHm^-bKS:.r9Vk]RR-:-Eng%8LIgSm+X1uYi]!orz#rK;e7C^F^vE3@+D3qQaWo.)H0S:1x+D5ARIzBpUs7GGX0wTkID$hk!,F,t+:7pS5xDHEty0~Z7enw*O!!oCNE*s)YCS$p8IyerSRUNscDMT0O3U@#6kZ#SV~O+o^PrCVWSyjWl0268K-iu!dHSw)x5Wx7JKIHJ4Jfw)@C78/;u3kxu/xWNT/0dJjxE-y_@D1LlW!WLY%Yd-Dj0+EEpIe^*dQs7v!3=a62?dS~q)*%oU8__8l1vsw;kOHNXv.qQo-8:D)dGIL~iz4+FafNY$Tw-QixUG:P1t;Q^7A6)f#0nqSm2kz5K~6iO$B;oxD&Oc/)fMA(Wa*0xLdloKg.)j9S*KvH0x7+~t&.fj1y$^_uHwVjZ:QmH(BcBRwzF^y.X1KLt7a=O3S_!4b43vmTvsBT$fRF?Bh*m@7HIA(dJ0+^!;wkd0ZgaD5$K[7D[5~(lom[3wJZwV3/kFj5i8dW4G4=(DOM-^78HuMH(;7rVwHl$gu!m4q5(5,Uhzm/QtSA*YAet=g;bgAk7u.DiW_t+UPW8)Lw&,:n620$3vf~v7CP)H!iu,(w@n9:kz22VL_TP6jRMC#t/R!Xz*y&Cgs:/aiW_$=ZN+ZI+qMF;I@ik$LY-Aih/E5aP=+ht[YGJ#Cdw3:1u1q4!XlV6qHU2ygi/uWaiA$m3m-q*DTO8*ObVjP(4&WuxCl@86wxjy:.UNJov;*^p,#CXHu$GoDN3ACJrtar3LpwNf^=5qY/K^xQOZE4o++X=cR&-.1ts]3UP6hqrVSxVR8eraajYpJ3m)DSI7O6JMZp4;Xr!LO*-rY!eMp[xRr%1G[YB0@Ogt3*-~T9CLJklB[w&gPJdrs0@h0a#*XAO1Wrd07q*N#02BdrxWY!=93O8dE0TUS+o/4gd6mpg(QHm5sjuC_4VM)nim9V01DT82AFBVZ!9D9o)f]TNNZc#_@QkQt5swp=~Xp^K0MG7j4vm%^bqT$hByi!j]etIjf3MSkYg~b-NX3HYbFtcVMqG(n66ezYSa*F+*sS$,Fx6B/),yEom6wy*HCJRT&#aTrhF-4*?Ug)IEDMrXv-S^BV85)Zo0*&Q[hM[7KQ8!qmKq*J8Oa:K_1(cTxH6qZsq%C1ryiyj(a[,6+3PN=j[o(V~Lwy2.Ag$*CnnY6s6l1n1zKS/1jClnd=mXO)?:C,oDWU]ZLKaazFlq[ELecs~!GT8(S6@&(W,OpUE&CKFg)~SC*kZEKszwn+08@4bg[6qZ3OPa+1,pvL3hVd~%EfkuX3,+Akgc)7](M/q6rF_E8cNL7iL!-2VM/ZS*LbQ&DT6RpofSxuAPhGs9~FLRk7x/;-*@XGjR8iEQKk?1h$_RJ9~%_bg(don8)C]Sw0]9id]M*5Ra7gmWI[E?[l/_*itgqWd4,[vL!]!aP=(Tp!n^3K6x/o[!iwDY&h?Ed-bWY@9DuK:D6Uvi(G,Q6H%W?TVv5!Uz42l2SJ?0[/qb5;$XOMTg.H%DA40?1p~kUJBv,O1K7c60ioFOFVMSarSYYDEc%(KlcLZ0]6=[8*+lsg^5Cr/b#^j*Jhvr2%L1h-Ld,$T?E5*E1.P;P_tYeBR!iu-BC4pGVQ0K@Bt_5p2x9b&p1)EKZD+0_@sn;,S1X39/CFUz?3cp4cz6BvQL=h$QP@J/8?T...7IfAu:Web#5C!88WeRW;$1epBF,_7w$KaykD^2]N/oE)yTn[E/--$eDx)E0,Q2qd+]w&5c=mdt)g*UYdmLkrBrt2^h$XAV6I?Zh]3dW8Wy9I^_NMho)h?j.ktZ,K679Ol99SaXfm?(#@0cWeC=5ryTD.05T#_$ThdgBUl!iTVh&~aCQSaztf:;.0K7N8YrMZB-Je;pEDp+vz$%u@]3yBsV!3U5Od[$eo_VorjJD52a==:EsS6mqC4(hGU4tvf_Ep,5c.nb=wtDF@HyY89MfDZvWVqP/s44dG]hShj$sUM$9(A,NV&g&Ql2nu3lvv%vvI09gs_m3%3=3M()aQ,xdcS2jYgP=&HO$!Jjk73~x((F$=%o2rF)F/v$m6^l3SEOy]lz!mh&htCT~!oJ~!B=toPSG1U;CM;N_[o9!F#ZJD8GoqYatC,.eY*y&#By1];iW^EYy2V@eN^.tqkgYw=J&0Cm6k.FnhYD?~zyAf6VOP5XKQN*VEen8Fp%x)jIgN@=BE!f.cA,PwRp4,^3M&Zs65bV!1&M2m2C.6?V.!d(^E:?;1$K~%2C.G1MRth=2DQIbg(y!56k;b(!~+[T#/XbI1tk].S^ZWyvuN:X)LFE?#B7?uvq?-uVPevPMH_SxRsx,*1OQ6q3AexeQU#%E-.Eyd]zL#yF%/J-ZIKGU+YkX$l?sgVrtB*p7N9pw.44gDjWPvuSqOl/z9WSt!DOvMNbs]kD&AOD+!SH_A!DW+UKQdf+9w[v1Edt(#jmyt5..e*taSlhlvcDL@CP6E3nG?la7Bk*aJqt)kfbc38*o_06%1l3E(/0s+sTC%flQL3vXHFoDp_,I!WQYOA.2s7f~znE?8s7/6QXtVs;.SQR9j8Z)B,D[iro7a.HeHKZ:mDK7?1n6hxk^.7X3IaiHgTHoGit=QCkUO,1x30D;dz7qZL~gJ^~@.F?d)T#axn$F(QZFwqg,yd^2m5u)ry_ixJfoBgMB,XWnAKa(3O(Rc^5&Shk)K^D-uG70g~O$BTo7!s?9JF,oLj%qX%pESA(#Efk7MlDvw?qRlJC8o?%?wGc;E91#OPTN8k)LMnB1Fu)cPg.=R[=.PH8ux?oWKez_uv.+bc99Rc1U$!ZI@Vb4p[S2iT3ok1cq/jOf,gH9Cn*?,:SkJ/AIHX[v13$3~fN^ZyUbNyS2(sf*9#~d:6[*)7#ESDy$!,N/fmsy78!)AqD3Z2W.[k+,h1UvYg57Ba]4ragSBGe(*DMt7L-V%hMQ@XtYNEP_MMMMbT&Uv8h?q1tSKw7&79[v%@lpuE+s#F6(O?7ctZ1^lEqmNndlh~.v-K/VVx@3Xf:C72SV1@i1T4fjUTzd$#V?5%3ev&duyWZ(Bw2]))2b]iO7npfZUq#NVX;x%D6XHef:c,@6:.tKWs5MYP!sPKm,q=Sf_E%Y3ej(,S$jC5?eYw6ZyFY51$&u[%HpqFZEitK=;r+0to%W6Kv$gL[+@TM3s~$Hpam_~NizbnP@N+u)2LG/737620t)MZxGTkWv0VJ3MX0ZvE&gm+G!@XeyQB)dB9QF[GO/9UTe48NrY-QV@&?ryg~8JbU-;:_w?Q+999Tn8y0$3_R6y2j%!Di#3Ll&nXhoejW~!o[prOgZ-Rsj572?CVYnH.n7YRrrLJMd]ugQg*k!;.b;wF)AEDjJ,niN,bbf$^hg3I1TJ5gOIS0FgD:M0Z49vc;Pg;b(fxgyW?rD$Pg#8$OfUeqfU3LkV9Q,yL(NXp]2prlcOjyzS)7Qdh.?=@#j#K47l=mn6?E+DWHEc8TDAQi;UH?&O&-:TqLF#$=sQ+Lp?h%4$SR:c.G-,)Ab3pLFYeFc&OL!yGcXrd&c3vMvv,D(!GRnEc&aIR@L8W3AqmA,x~ZWjsP6uc53VG8q6%bZ2N-aTq=f1tQ=E6?_jgB6R476?*zeh]_Sgd~bXg56VvR]:uVTPD!5NG#HrGn?HY1uVe^&BBNQt~TLF-87azsz52k3T2)Y:V.]WT^5H7FsylDIrvxC7YeK@fQmv)tO$i_5n.3G,w3W$DptT*[4#~xwvLNFBDG.~yAf-NQmII/7A%p%W?WX-#Uw+Dt)ht8vIP,Ilv0q0rSd4w3xm=YgT+wUY.D842(_ji#VA,o73u6Os^sGKm%c?6L15kDClPEWA!Eft2Vk=LEVukv))k1BkyZ*:0+sQFiqT.jSxqRe!YmXVP5%_k#jSCR]34*%tWFVSbX7_WQ.5m,06?m]Sq3SXi*S@[DFt3LvI,Z$jvIxq(L=D-T//IJD6k+]#ud;/T;Go+-::%6VsS)YQ0VBd$SjLYK-zALkSS-M*B_.ag.9^m(4yYPtq9R=5L[5%[tmD63SG(-*+n6wS8._2h[1pU-H+6P77?krIts&[!Fq)+L1AIyYLKujED.zVhZexH7HtZ+qMXWwC&5G:TX@JpTr1ktWYHCPg/,QD$^Bn:toVU&Ojwn-EMhGF3ucNHB_JVXUmwEF@?%vc)%aFU6]n0W4GJ@et7rvh-Z/PCW%#H6ELuEU&lSFGwH_KFqPXHk;BQpcTeG-P-w&V1UQrZ.MZV^;WTMtOua*H=/vk#-jASb63gT[QiUoM]XEH*Y7@+[X5J*^i7Pqu2LJLkZ(6)t#F-L8cf]EyK9D!,pT8coXG%Atw5Fiy,#aQ~w0HWJGu~)HKtXpi5?;)kC+(7J&-gBplir6X?BSpOgTo%Hu2)3sY(A,v16,4@ioQk5?*j.IOfkg:I@^UIMDXc.U:K1=BD[E--BE%[hW,(aJQHeOML=N_eeGL]~MKgvAzT(?#uWG;p-8~O;/6)!H3LX#;Vuf,ENZO*dSfV&#/X6%e6pS.~N($rai1Ni.um%b=qOoU%1rc6+Sw5hxI4M!6O_G^81rj;7-NrKpvX%i&SXvkOEu1Z/UZiLg7NV]pqc/]&6.dxVpo&[M$+krr0bsrYXrQndEqzp2aTIejIW,Fw0*DPo%fVW[Tr#+_A_b~c,_4pN#fd$NoZ[:bZ.H_r!GZ?%vr+MEL]cfxMtUswisMZdgN2UrTw4N@qGVao&FI1hV+0RGWKhDWIH@vEUKChr6wB%.BZ;v?&4NW[p-Tc46UeF6DQ&P=r4~nkeWQyHVwt0b*O6[eSFdoZs4T_EB19BB1zfO,&7#TGrKWLPgizoZg~lwLiwxKmdj(tvL-oV2c&wbE.Q!Ly7HJqOPm4N7$iPLjA!D?7c;hLlE9byd#_*yLh9Zi@BAISQ8.AN,Qq?F#lq=_=ytx$0MUzSjMPj#WvSIN]U])DeaIP#cipdHUB1L$~a7V(vAhqt]1xq%p(6je_yU.vWsDh/MnOInqh/Qe;tC&]877TbT(~94F!e!-UBiN6?1[*V/w/Ii=zYx?3m?X?)O%PPGKY.E20,7Pkn,M~ZQ8q_jkSdYXqmmTB#gq(+(&CGAqaG1Ns8PBgmLMp]ihj2hHieW=M/%1IMef1jVMV^qV1TBHgfTSt-uPv*Y1GNt0**HXiy:quq7:^M;SV:FSM3m@J6p1Rw[8z?qOk&YR=X43IQo$QNU:Q@fDW.4QYW7)c6Jsm#b29:q+*lQL^]bO9?#ELqe#I/5-+avv=LN6cv,Zlwe~F9zNA$ZD*XUd:J+Btm]q:aRAVXNXg~$70bKnHMQi6^70/4CRz6Cv5_Z])Q_$;xR]7b[h=[)9!majL09ML9BFD!:da*[MQIWu,&=6k9n5le[*:G917/#KOFMv]w6q$=GGro44#4~?sK4,sGDIsiAFct6/vT6$?!p#Q,BY]~&QKta7a4BmLMBEfUg:keBCPIjVWokiAe1Z!a1Sde;$U;D@rEZa07+Dm!vw^!?3x!Y/gasiZXYN9!FtI6N4Ujc$$gSsLl@*&[7TKgL!HTdkxuC?^QDI^(P~fedoEFeq;$CnCDpsgjI~D./wu@5EBDJzbwvlW8Qn6UDjx36FWSbPT#ky?ZDB]1dtco#7lu-u%KoTi5icyCa55.z&MtmZ(h@hDl.#bk+7YVK@.BFl~!U2U)p/:N74hX6uEsWSzL:3cGVmu2m!o1mqgdt1hSXf_NRVjJI0nHW-1!2.*0V2VMwiU5vpj,9m/yEK!3qS1=pe2tIY)wL@K&jPn0+3nw7F+Txjf%uYmScs4!DMZMU7)2:E2zv?xfW73henG7V$*HKIdN,KS%(Oyz$+7MIJ?~5qnG-%#P$$cUpx@h[YgLpWUv.aMHW7a-G(m,tHJSY7+6K]77Q!l3k04PGR4ClV#:nXxUgNZeRx)]76S$;6AC$toSQ[u!C^Cg3u$s=aa#t$$?fvlEXJ5s,xNe=4vUKQqRn[P$:C&rSbLDGf,Q!4TDug/g/G&4vI5t:v+yBWa99NJ?[t7-i,vy^qlIWgS[WhEAh*]s4G2:16tf~J1&X/5$zesoabFc85@qtJ:j8fDQu+v[*en:dF.%x9#lNPD9zwk[tVuCo%vf9S2#zbFi(icv[Ndnk#faj^i!_uMfo1*z/a8orD1*FPG8SG+nEDFEqTCpT#,U!tGcc&DHK85PcMG0x#h/EC#bT/!wrD^8uu%T+.HjuL3p9=uJ@Qa8R]#ROpsySOGi+8C6@c@ol;qyX%[AnJVOmcDY:cBeDp(v/-uTywSlkM$!rNa(Z?2=(VjH;@PjOsuQ2Lmpo+%ax-;EX&1#z(oy26]XrC^^cv]=RE5,/?+3dBMdy2Y0JaK56Dh?6GQ@b6AI7F/E_,HTY[w#UV1VQ_&So/~j/n,&aLp%8%5D.qIvk[-FFB5;]?0/WEzLP2D7Qn[SlWGR.[c48J91$d1Mr~-drvz*~uj9KZp+~zFm3h?lv:V,k&T=wPpFtwziI]-d17KX4a8-XYF(3,@Vp.LmDh-XhAE2?wlt[?h^F=+0Gg38zh6d@IHRU$C80xb*htCSVGg=@FbouaGfu4Hj,L]:T2Ec7b2i*1Y+DaBRwQocg0Xs=fG!BF;q!lmqL9zkvYR:Lr]x,3U*Z_k.hiXb-9wT~9[MQezP76RA~tMPGM)LT.n&~7Z*ik6)gU&UmZW^pGKaBqq+Y+h0WShg:=o%mQw7Ge,6w+i%f,?B$l=k[etN#L+.D8M:X7Zwf7zk,V~!h@I7ND)n1P/KhfC=83a0PGfkbRai3KyGZTsw=ut[+XK2MPs#!=Zz.Xt9Marj9GsOUN^ch3w-L[F,0:WZQ)]z5Ubx2+L%_)7G(Y@c;)2$oX$lM=mCT8Vo.Q!EWxl*x)sx;apejd!kngs1yk:(!D6-yq6%;HxLJD$M*u4oirGaJumxP_NXmk:2(ChL:Nrxh7G:xv:.ar@i19@YF.#_OhoGU_ERl3kx)plVGf0aM!j^F1ZQ*PHTWMgeh$^Lghm96o#d+@G!UD7stoz^[C^8/G[*tgA3s~kB!G$j-WVgbQkgSTqe;U=:6p=%LCJIcdi7e%Rp,krT/uo#:DZB($ah2ibuqxi@q(MH[$2u#6iseld)&-1jX!#.cptS4JVx(A-6.rD^mWo:6-FQG~7Kjd+!OZ1?p.!X,XmGF:ED_6eWfs1ki*?b)$BQNf,aso_ioLiNc!e[AZO8((Ah:Z+CGb]w7U^$CJc:iExBEpq-auEelc/d?Ed4_SB?4~=e4dMgg58k;ZSinsS2ysto,NrlH3Srg1y+6w!Q!^Av,ZJkj98R@%nT]u3pE)QXGMIVaC8E)V5,-w01#I(7Srr5G7EJ%kl-mxflIRDNQkgBDHPCGcouiygD8sM-=ZGPG-w5RSnl^)q$yY+MVA%Dg*Rx5$AZr:q4]BKpi@7NItVQ3idBIYQ?h#VR4~HLu(But-kZ!b6:xYfhzjv^!vn/(L0KW9FyN)5D^V.?))q_(v:*$E!p)zBg:%x:8Y0=8q%$#GI8yFt2K+7d3M-f0QN=;aW%i/F=S;p=4t!Th78h.T*NRmynR~?N5kzgGGw7~BD.tGn;,pooP_~b,Vy9IF7h!BpSn#N_uq)8mKbRK%1(xB9Rzj9]rDy;Uq*#3Ttx78y3dL&[Q?l9EOu)k5Xtw/P*r,+G7Gwr1xr!jRhjWEEfn1V-GKj5^D32ggqZP9nBX0[2!nqqoIFVO5Q1Muzz%73$?d_XI1!xC~q5]cru[9t@q*lj:ToNn.idtb6mBkJISX,jWNU+Tz$Cy:X6hG!E.ci6_zCcBI5oVCWG^020DHix![xbf=afOQ@g2!mZF[,JiQZD$e94WqZZ,?FpMUKY[VM3L1ua-qCa8q$[je-yYiu!~VuZ4YWVTa.^n5Ap+kJM8w6ylmF9*W8X*lfj[0ZUZEdl.4nDU_dda20uGnIww#0*6C^qESR)Su_8~N,K7p9ETLNMUxDQf.my#tA!C?+*6HEk@ae%it&vVRE2y&XHg/_/(c6ihMZXw7CK5Qu!:cX-C_=,p-f)Ymbk5nE1F.feiqhHZ/8z-!rQmS#UtS/Od[+hxK?/9G*a*w[FJbNi!QAe(gkO?ZNnnraIItU&/?*K6?sHa+KXT7x;e;A0Y!mgPS~!GDz%hbB?0]sfvAgsB9Pt%h*4a]TdF];mM#wjbU,~TY-r36iY=dOvc)t+NeRM.5U.ps]Fqs;6p-/pVv0-7lyk+85k?BIlOUsXD/ZLEz7+lJ6J82n!kQk1=c~LQQeRN9]w$(k6gw7$MN%z@f+CnRt:r-oSXk%SIP5ES@Cj71gq^Re3LEPbJcSN7iCihiIRz/UVzJ[0D5UKnu#]2C4pdhw2^PsR7LR%=tco~55I9;kaf.8y5jb0SUy98giL;ck7RpuvjW5KGVMiV!H#/iUHpCn)6@Pw4i3==@5gTI_HpU~[5RJo9Sd:.:t=gwz3AUo)kgCJMfjas718!:G]?D99xs(JAfo+-XfGDc=u:rR=E^qPBO4SMHZOAu?/=WG#tq7)aEBOptZOoB^DKdmW$reA3lG/(.qO)QpN^8ouR+D(MGAreDK-DlE*(=bMKyA*&$_Nl5KyA(v+ndtBTl#:2z1e!qHWKiG[q3e[Sn(jU+nR:#S?^K8+nfWKQqF*cXe?4D3vv]!MRZe(+2X+NwAWE#WLnb5U$!a@e#F_r=LxJ%VfZNG:@Tm:fZJN3wzDzdtJ-wXwzxsygdLoT.dVge1qRySX5zMRtDr$).XMqG;7_FE3LO?_1x1/H2=SQ$@/T@[2o1HhlZ9H$iA_ZM=.lDs=Ihj(.,]%!Hw*W$kQ,^+uZssQ!oo$EfnIPTB$%)pEH*e+M,^g=uu6*r]jMNIAvV,IZLH/.EXmkJuNK_kUiu35wV9R0dCmyUu=D.-E-iQ?cos~^X.Z970*v~FU~yTAwQSI,bKw!TBExNL8)=#&1PyMWFhZ@tWM.(=Yr+F.rBVSzpi;gZ:pUzjP(p34dQdFt*E!u52M]1O3j;YZqXl&mWg&vr=U+?2l/xV4M1b0xv0PVE7M)xzg$fg/C:v8TK43y?6.^axpo;tnvA#ueN!7xVtdSrawXm4C#;pgsrOgaPA#J2h2ozHo7yrvKLcJV;=j*+~QvevZFf1FqLTxPCmMBM1Ky572x7eOE!UJhR2GYvkBEbK^tC3.1wlf&7U-!z#QD!Kn&Mm/A1Y#9.MSBtp?#aU)q7NZ!C]v4Q7d^T93M=(%GliG+L%~A2kgi0*3AD3]X/H5i+;66=dxQqk,&-b/iNprd!=Od:;t~5AOu?#Apyi*=jDV00EPzN,E).fWe[pF#f]AYhPC,nRR@IW,Xe,0aDqt1W)F3L~,WeDc6~WRg&WfZ_xyHpYA!-fjKH#WjEjsjCXB7;NiCYUpVzw$pt;?aBF]jw2it!1yu;G/wAaMo@-ti^B-Q@WF9dNg65ka,Gb8B_^*4:1]&vM1aPTTJS6dPI&+Rkr4hM.Zdt(DKk5*dgMBDnxX4pzvXve[SthSt.iV$b#jwqa$sxgp=C4p9,c0uyXw]ZUNORqL3x5,Z%mAhs4_g*jb]f.lLLYG&Bn-BAOGghtrL%-L$=aWBDJxZ(qB#0J:aHp9ur#6/:6al]7L2o15#n[4pSI6&hF!NwSL2$Bu32k/vQ6.pvhN]ZN-k(*.QDIW/!ZH^CyJIyRYb^u4XNIw.&#U.?EFyhCrtglf=4)Ktf-G/]wEBH~66#Zf/TnZDX(7y#RaZl7jv6!pzD4N(/gA~x]6Jm-J0+eJ0gn;t(QePmX:wEPO%oyScj^3N.XA0,d*)-[xp/OJM8n~:D8CQ5w81R70EH9W;pcT;6eJu)Aoye61Ron-+ju06eZodl:0;B*=U-$jpI9TAW&LIhpSY;Q@&;#4(b^Vzb1!QrHjG~CxuZ;kLY*h:ByEH5z3kBg6;M0T.XYC=qSh3N-1ejU-7F+TxlnPo:x-e#:-b3l_FUYdsExjC5h87U[fy)Z[K=b+_bc725-:^^^R1supQq#z$gexa,)^M8)g[c4cL1LEIdIkINSdwCw$gtG0fk-.P7GTmX)(R[k%XY./VOXX=EEu,!D;SKZjuq%UpT:$?R_hs8ASvezxE4)JO9P8FVyjh!Q*muRJra-)gi44;VzCf~IWbGgTk0?clq^Ts#X/S5#e4@~r6S3Eq+X$BTvruH7[uFllx$M1o)?+7P!K5Ta],G&0/LtJk.nf.Q+VL6kS(*ctLqlo#eGJKj+dLM4TuDFz%^8e=muvmE(olOEWrp@B?Bn@g?3DYB9~i5@@1KkSD)yzGAUHZUjr4ZMVJtapyII;t^$R,=K!b-fQlPn/vKxEikK=[3gcfCj:Rg;LxQ4+sIoCZmn:L!9JG8X:JSJRVn@:YBFk@EVF6j,Su5bUm=6c_ZhsZJ#dOsQIfBrgt=-sdELCgh=m;&JiwLh3J@UuRaKWO$z?w2/+2~e970kdb8j6+*5D$Ba9@IKr7V4xR9*1QI7HTpe9!G)]7Srq;Jc^fqmu1Bvn_[R6m4XG4K~2X(A._c2G6=Gcmvco+-cuZrQO0mL=k++xFL.&xD~a4wwiJtMdK(L2cn_TaD.BIaqP3^,190Wbf[]vbVG&L;R:(,CNGTUsBZ(Ep#STyk=nXFRuo973NK(=XfM;t=*itR.gl3%YI8%7gfMy)=z*ofpje-q-id8ig41-8!izUhs1cj3fh]grO3+s@S3fP(ux5a^pOTc2/h@6Kv&/?~06?eK(7KdMG78W)l7Iy.t7Y2MG6gK$I6:~_-FN#&(!zu+cVQ#_h(73M^DZR]DDGlPrEQwG/Mm=d?Q5n5pRa^g=BrHBe08G8j4Dc(Mi)_-_Nri8jZQCNvz?]/(WN/%77T-JacZ$icz7^EA6jX&7twTH=0HPo$MPwzhUsgf?2(4jJxHww/AxV0CVN0_PvB.DFEq]nsW)/d1g9!;8V!A:FKmkrES#XH2$SV[fyImGrg^G68?uo1[wow6ROjjJ(,/r(+AV4cFfL2+Uth)dJ:[cJ[0Dwn8oCH!B6tosBZ-K+~m086R(Qc#SMDVTTEIS_qqZL.PEo@R^qTrK7juF@Jb=Y(]o&phNgaXRgwgR)imxP.lT&iM@SgBkg418Jo@Naq;hw&)-Te3K;]3#3!tE;7jg^:o.;83MJ#2=@UGUCG(rK]mtKv?]~TJ$an3g#vid.BJ;Zl+;^Sg;iRC0ut%EvL*tF%_kL5Bm!vLXl)e;6F9*R~-axAT5)yLH:+C?eTn[b37JAg;uy$;Si~q3LoC#L-eVOC=e96g9]atudkYmp5O%%7W#_O#^r~?x//,z=n!Ym;eL.!d/6w%fky27v]xP2fL=subbBXAh[pdAXbalAsAOT@Ljd~V0pC(YVwMO,0f@L0DHrs]ydMh~5$6yIhy/gSUqw~L(zGJ0(EyFHMZlr]E5rO&Hx(/tvV)5Fg3tT~TY+L;Sr=3JBq:)I0ZJ9JYl&qGG:H%kg?@]@JQaro1uZ)W&H~BFvU5ROI8;9*@Ovauiw_Gi4n:0jO2*:DD5hG[0JF1(0HOHNjo;z%6v_)oL.,pnmWRcY!C/M$9[ta).mZ0ExYq.7p,8J=;x3deKp-$cyxLZfGV&-cLL,2rb(#.g1rJ&ZCPI-UtYm:s@*iqegN7+(ixQR-QiX^#T&F@0@=q(sWB?&:6v-Lz#ESj@h?9p((Mh!-WC*edDA0?n))lIUE^Useg0R?I)p29QQpixL;kSSMydM,+.v)Q6O[;!dV!$Cz6!^!/1uXjrFv6[Q#0q5ZN#d;urP4uI:]9jkSdJ:)3b)Y^hlLhuL)-:qc(W&A=SIn*6v:n,8Qxt=-J_4MF$#w-m*Az7D9)f(cNRG4BSDJB0f+[gj@U]%VvxGUjxkH1R=nHpLMr8-+]+Z)MV-/7G6I]7uD;,blu)5C!Eh_fiztZ]9mO^HXip,kII!sf8Pr!YZ2itFxtKti/z%iX(-QpN6=D%%TMIUIi+hC/p,Y:BL!hP37[OCO%8,D.ud#aaRy^m+n0nsalu:3Vf&rTF$WZqfaUdzk3M=($GldP?Sm]EX*rZS~jsQ?h6;3jArw&FFeXa,ug1vb~FY3d3LY7@xj$vD2Qs?kPC=BmWAXF5j1tdiaOhS[frdFXuNK.q8CuS@7ilkx[d.8ILOCn-#h?NdU#duL%.AAMsDU;W6-_nNni5iOL-.:+tB/JajS79)*cq?BzU6&Mv1tM7ryW,CL1PE~B1IdTQMUH^9lER!u1Sn#^roxtu?Jn2(2oRyU?+grhQ:ucBz@HBHJ8V+Q750KGBnroIuRKLF0bab~[)IQqDZ]u:5fnFo5gv+0BCb_2oZ(2KQ5GnxoG5dQ5@%Q6MJ$YqTcU:lL;[yxNFuy)q)UNkj9K5XiLfko3U8eh!G)d+W3j=U=Mh,$Os,,hXrd-uXNXgZn1K3O*uYie&SVlR/8Qn.4Z18U43t296:y:_nhJ3zykkWVQD,/Ua;r8TEJ#38,xbQBE[EwZ!ixgMD;v,HS1(AUQYqGGNP!gV#U:7lL1M;RqdD.P$XQJI=UVE;EBH~86#d]U(hA!j5C%gDQi[N?Nd=CSY$!w*6r[*xJVzf27EvT2]^iEPg$+e=;g#:5kDleD?4)/A5CK]MVT%2IlPE.bQOOmLMP/QJ2zQLvFoPaaKNpV:ETk_2x)di)Qa.,b5G+UwSjsX2t9=/=6_2L$qs)N,TvM~)fD0MgD:6OU.p/QqLUe+[9A*PyJpgSmkga9yf)uJeArc5oCQyhGfe2DU]87SSH^Q*Nirt75xP:8XLw#b9-H!2q,KbdW6_u)Xk&7kmk,Ej25nNPa9LTaIDOPk*-_ps&o?Oi@BF:gY%CSx6Qm+WG6f1oo$lVp/NWvo;3U8Ve6EBDg!wUv=s[*8:ndXb):Jb2#SbvzN?ef]-6KEFT#cZyNEuz3wvS-yGuvvZ3ygn.=i+:IjcttL/W$:cGxUWBPAyich6t%1=D~k*?*Z];Am.=:M-/K~Z&/FXQQtq&~9xLQ12A:w&g/1d_fC9E(tW#lLpjmGq/UyuniX]dW*oACeTE2qUfV1]76&PD66~;kD$@pJ9i0]QJfkT1f7-v*mEI,&-I26l=WQz(~g4h5B1fg2WSP1~M6fLumExHwn#g@St!9ugXvTNaRFjh_+MnoxT3h15^afPD:T?u6Xc&,v*wcJ/66t%J]q:Bitz+DA_ab:]*cksAiKq)MCrY)ybtzQ+&#Y+MTh&R4XlLx.x0y,uN!r-yXRKaj%SVOS4AS:bkWdRlk93d@j0Xr5Z[=shbY48vh#e?:lvLcY2u8?=yAooZR5VA87yy#M_7IefZEr&Ei6geOuiwYzb$kIicS.1sgCANf;ZI+zGWa^hE0=vOJW#L,V[T5^fchEsBCjv6tL.P3pi*c2lMIzUTxFX.zb]hd;yg~xp#wD)H7Qzydi!fslQbm@5tqF(Uhw24?Ax.?IUNEr2EWVgg0~OMsmg.T]VzEmFT:)DlR~Yc5EGbuTZqOC/g%KT#QUZr2xL46+6jz$)6pcGR73eS?K;+=n$zKH@FPsZ-Hx;HNnm[Kp0-:H5&]0UYfk%Avz-Z6g?dLZ?;5l.:.H$l.4j7?.nt(uC6_xmS&.iFk%;bs4p-EviYJjd_D-n%oJQma1AT74$O&p41CWsJ92o)nwk-gdFykW!wvjH6w3vCHV/bn!U(*y!J0dlj*QCNq9q=bnbE%g9bLOxv994i(0,Jun[1$,q6P(re3q*dWdh*/)s--1Q[3U6c-D#e[yP1T~$=UI$Ci(pc!6tn~?tc!IP))9^%iK&Vr0/JO[?zmfhzJg[&sb0Zg)K_f$vPvz!3ve$LIz@LRW]qO97@W[dhLBYZ73WMU)Qbp$z)]66=nF+_[arY,DQHAlZ5Bn&rXyZe#T?x?MVHwMmV(Q8Wd+mNOt!+8Sf%2DSmax17Qjd/RtpSW!GwjAF/hmU,/MPqD~$M1C:5Q+Y+MU]qTj8:OA$z;S#Kb$W,AeZ**@KNg^G68q5[$9rD;Hj.WU];wfZbTipiQ3NrkVS*rDRv6$A(@Bnc.I$$mvIQDjS?tw?FeDU?g#hZYy!H/c?!qPj=MGSOS&-shITXt7IDS$v4HgewzNUr81iMPhghyMmc;w$A_t*ja8c5R,c)r&LlG6jx#[uZqs&+pfh]acAjb$+)RnTrE?r6NrdUE(y;Fe,+JcntuvH!r=zm?;@&XR!q3H&;#&HezX/%CxkBxgC+uE&uzpC1c(rE3c9C*B8Tk+UBO7QS:?zw)H]xlfKbpCJX4jxtvoD]j[(O4L8K(d8?D%vD6Y6zjUM@^LV~C%LMd0YxiJ*UMPyfsog&RWuZ8h!fLKEa*q3:BtCDw_DP~YW;G]E]fxU^8.,YI5mkJ03Z@g7C1%b]BR,)JXu8[qQI9C(?TrMfYiq.;9QH62PUvt8)sJ8]doK#sFOtk(f6G%XUE#^r@bud6C79,#*G:Z_E5DBYnFP=d,ixfBRg~AIZ0.tazNC8s0S.%;DWGb%66IK;0MOLm0MCHi61+sYvxMGL)0GPqb5N]iyWZohqK(CR_m;T,D7TRhn&5Lag#1KV&-sr5d!-xIqViXl]]P9Sxc1y?i2tcc:v5qK/5DMrW#1CoGArtfj4HfYEBEAb]ZOEO)H(:_6-SeCZmiP-FqR,pKY%xe&pCS;MwgS-uR8.?EmaZv53l)wPTZJ5/WgJ4g@=P]_957Qx6mKdmi3/52g+&E4Az5j]9jKylDS.du(,d7c81srp0*,e=BB4e-QF2hG&MN4rZYvgdg?8((5Us.aMPoOJSi[kHZ%[ruC2MUFMBris$fb~:Iy6!a6?ytnoQk)xm)M0ac8E_/y_1Q1!DeV8nV6yuD&7oJL/_Xt4jc+BLYy)MPtjQ5Q2NNEt^*M;M,&xwvyN(t]Gbpax*$V#zA6+u#fX0jKEkJ@t*_8$AX:)&h5#vf3Q.TDLIsb+OCW,hK%~xLjD%P86v-X$IErq0sRKo!QA]Y_k5IILDP/rZN4#$UCM-W+ERqz05RgPhQzu_7-wcAk.x:.?aD#c;myA*s70vJ~C.-T##N:sGu^y:TF)*htDGlsb]1m$)Xe1sh9McwhMG!s.;E-Zx0I8A4aI2r-$cRw*6x;Vme+xODh[hy)u_&gl.bbbbD2q5yz!W+nTpJ2/La!zTFri*9ID25MSup?Tf(1Zk[T/IwRj6:QS_o=gT:_([(,qeWLp%?Eg.P15sbZ%;Y$&l~Q6&UTOJo:[EI^+/g.cYhU_C+:1PGGmnZm9[glLk*Q/*9Qgea2NZgalpLwbS%5UbwdW#Cwb6uJs2WC_up5D4pT[,)i-u$4s(-a2b:^7fQbE5rOyPZo4[AVX&oBMv(]EKDpwhYooREOsD55)^Sx1q]v]g.)q1roxt-ts;.j08yCm+^(-D3g$[@uEmFqUr)lZ@?,XulcZNQ6huTRSBh_Ohq47Cy9?NhAVbszhfFtsD^0wNffTYbVULO&ZLSi.c*BSZ)y^-Bj*o~CVv#llp+U],aoqs[3t^Kpt+A17yilCzPyi[@3Zr/zaz#H+MYRHq=S=vcSpZQp6,N:%eu[i_jo.~NK_PMOj*z2sD/XYl$Q1dslC+9-!r*-]E.sB@Sr(wKv;z-6brKY+g=MtFAmX_Jtck&1NK.y8k8UfP%s@I=SIR4VctCQ?=R_*O7)*H[cn_ODQ3MMmLc$?i2Qut6BbRps%Hj//@4ol/Xn.hw!QfY.AXqy*T^Qi(v=P=m[AihNMZcvAYJ!(ouw~I-Y*76WOi(N?3M-=C,?G]ET[5A#c&^VK72H]Fh/AyuWAs-@6pNHA%;jfem32jqp.hx09r(8FEYVz1aTY_q!n/y0e,IN3CK8U%1unq^3F45z0K#eEFr_:lShP@e6w62]PYVn%xueB&REQb*!HETgDdqyAMG*kPz+n]ZMS-RSSf*6bFnD_4o(Nn([pAIigYhW)RbOzgcrCUh2ALJU;jUC8U6B,p86Gqqp49FjCdh0P+lzQW6PH1okwkiekC36jEYe6**cL@(Q6+X&Du96I5dqAzF(]:=EHHRkL/_/Cue/L@g0+)]=3B(D@yoAKt=sft)LY~L4G/3kc-s[hn[LiN$faTf3.M19,z@4^AqK&*VqNgD1kB,R-:-Mt:48^2TjnUT,Y9:lw__+v1%/NFpklG_q4n[dY*H+6tU4/-3dBwnfJK)9UTdP?k!.]N,g;3VxPZ%PrHMpD2#g77AZGLyyB+Xu9i0#g5F$BuZaNlvWCdML7%;$9c!ilz0mLyMT-=~Z7D$6&,1BT#40wRvDR~rF]uSnwmo.xgLbkbuBN0=wSgfd~q$uSqYH*Y*MWlv[;c$FAuJO5IELIFinno!(3Mbu@nFT4^Wk!-iD6$t3=YqqNlxY^!eF[rX(C0,Z!Dker*Vwa$Dw::DP!v&RDR+v&LbE!B*HKC1SyP-=%qiVeY9JPfhYOX8[lJG#Nj)Nq(5r!g:8MrXAQW]vuNGyXc&Z9-Q/5jx)uI7MuMPoCs8$zX9ri4B7:K)mEJs9A3KT[IZk[Jg0*clJ?buj^Q-W#3Xee/%@CFRZMSejFrGkhdta]-NU]([gM=A~%ig5ZAkB57O$3R2?=nPa3H0ZI]D+~ly;,g!=2hj@ALWcbXI$:f5R@2JJKq.WRSU;n3#UZYXO(Kf.vCBbU&]h$!I(jTkin=Ok3q=W:Z+612xUpH[2XIxl722FBnu-s2xtYa=-aDi*6Zo!LD(Hw(Y89x+4lRl)f^R_mWZ?=OQ-a~blq~k(G9;x*1rN!Kf;^j5qCbH^I9ZY~,+U.33Uas.)[b:2*MGvTp#Y/djA)@jd)D^@Q-+z&NGro&LmrIXTr0(,9IO;D1$]6Jd%_:@wS&P$cv;sx6n]Cr79AiULki]x&pJh&(O+,?d7!L)EfI[Z2?2&)4b@Tr-/OT&lM!YzfKmwSh*i4~@kJvNik&qTT;L$!P8^Zypr-Js.rr1U75Bg=^B9V4h[EIz0b8kp*Vv:oT9$lP-n-vaD(D1I78FzZ73m7XB9NH]IZ.4*R%u^Zs3[~t6IK+Q1$ZP2(c,zBulFHMV)M3e*rD,3?e^Cm6h4S5e+u?w&pQP-0cT929RRF-E0[!+n,(54hg%B!qPbm#E:TVxQ21E0:;_Z(CL9#mMGg&$.,(hgvdJ++SXI41K[1Kr3c[F8=.ooGUzH,UP?T$z8F*E=6?#lj&5E~;5Hc%;5]fHm%0Y!Y(O.6OVg/,jAHhkJSoO%JcqvB/ew,GE#bw%x3!-qGvwNvnz);A])[_:)ifKg=VucgKW8i^6=T7zx?!QR.7FSCv1.OP~sT0KvaZE8H$WXL^mZ4.vS79ilNG#j.GFTOW1!a5+:Vm~yp_oOYz@QEOqQ$[z7*]E]xo]~5iYu8FO~qq3Lxe(]@=r7f$TV5v6;4)oCW-;:$2vuw=lE8S$N-WlDHN1aITboM6!;x?(~vb3QY/7(qAYV%L]1gC#d9W$-3BXI#4hya[XY,mV#NVg/3)ai1O]y04I-M0Wz?AY#zF%#fScjm!2+AXP1xbda:.y0/s+ggK/:%G3P&9jWd$R0L_^jVRPih!O,#T^Q*oexCMb]W@I4EFg$[-8G]cCqT+@k.7?Eg~utZYm6uS5*pNd0%hpvSz+sKpRBAhKnWZ@JkSJfb@m=GU5,9i+EMTf+SyaKtRrIe9pG*cxAlA0?~iX$Zy1H~qlN,;6yIIP4[O59POD1gqJb(B?W6tbi&CLbvwB=^f(i*bs)2oM:/CWVeHrw!=^UIYt5R:VS.D7USF4IonJ6;1^qTMEKet:8s3Ifxy,%zlLs-=,w$#EnD@5obn1lkl$)D/#Qk&K7wL1hWoqhy/3CnuT1JX$XRwV5S&hJZM!S6?;/^Ns9YM,jc.AAy%=Y114sa%,;WguB8P^/ZGDd5IZwBcMBGAh)+d1F.pWJ11=nmfn&U)cDSTXp#!or;C[PBDQAdO#TFpiGX=I!ln_b_5$6gWFc:/X!s8GL?IQjt=y[%CMV#Ua%R.L$/2wwTM8Zi(8CZZxD&bsK*A;R;Aa.7#Lljt/4lxSd!nb0=z42q5P~%vk#3:0#,MADtMUHohw1SYKt/q9%m]D_VE=CODigwEsnMHrMNj:6/P?JcvS71=S6w+EKD2h2Plw5=-F,%QD@Xx7IDCekHEfkN;C]T(g-*$Y^&oNHgRt$KqHz/QuL!%U4g[8E3U;R:OtQBEf53]t0C*IqDpL^__Kvvga#BM5.ixry[D4!gt6BN^#9s!F.GR56RidWs@=daj,I+V^pEK=%!cz7t&3N=M(t3=O/MFxVYz=-xyGO6_&M!]uIbFnD2*g,2MazHKz3R%1r:V+b1WKu%7P=+NMl0Z@q78blIW)F1Goa6[.qR&i4/Fw+USBV&/NGcByLD9^!N,b#+O.)wPnK9@s$toa~3v^?KRt0l^Nhl(;/&ulgqD)pq6iC7/.qAz7)WZca5mbl*A[qn*ES9[l6ctw,b4d#jm#gLlMROpDWJ0mcs=Sn=/vXtrgzns2gjQk5XSOQBi!:b+dj)A#,)BOlhr^bjVg6#9z?^2YM^fL*AQhQB;,j7FAnJ#2i5B#JYlVung4f$c5)oWBTT:]k;kwBXgwYn!?hIS4PVgk=3o!x^+68(xVF*H(pLg)#O(wz)@?/Rh7g$ku7GI7me~V#TgWm.eu_zDDerT?pEdI1m#_!0KP~D0r!q_;;4q.2kI86kwC9xM!GajL2;4kkAtz~go/KA~y0/8yz0.lL#C+@AjLd(U3&/FpAQuN=rekqvn&utW0#kYcrdX/ww1ur#,yF$Si0O!fxn6Pq5R=7OI7QQ$uunPdaoH#[f0ao~eUdXIEJeQbQXdvAK.HQs.1vyFzr2=11tY@hG@*)9773wQxibe$%&V:+AW$R+R6Kr3xUTvZTxS_Hg.uq2o7QQ^zkc!o?*+d1OF,V^,=bIoFDOE&R;iF.qx9JNq-)w6X,O*m-S)#z9t^,H_q4gF:1zrsbD_uwTrc2Rm%v9)jk*FzVC/Qq%vWP+16?kS,9*ZtM5FuN[LblLFJ;5MsD]K%+td9F;JRmeem:;DVAIcP;1ten&l!BIG=8n=gjDc7HtN;R4Kr8,XS_m.e3jZC]is9[L2E~EdVbJ24xUN)jHpE(#6.1y=DPD(Cl=@0ZLCA^*V#J$-/kZ$.Qr5@,nkdYiL*EYswk#aB3keosn_E6t1c;yV1+S!w6M~NT#0whLl0uIPvi^[?xKo!9LSilP5Drcpv43wG@Q+p5oXoB&b[Xxa1$=rQhfpNkitGdw[Ng#AMULXP&TehdQqcki@?~%_]VZE^6.M^]42qU*-K#*Y4~P,bJ[#@:A,M~7yAZas!8!^r-?51Li,B&rSHb^W04tTSbo~^.g(2jNpTfZOxMN]v6jf)izyvL[iv[sc!27cVixZL%VMTzxMx%m[#CBi,/AvQ+0Rq=LGccvFo(?bP^L_qeppAt)8)3!?qR#q+g8=:wR]M~x!8]o(fxXZj2w3jOKIkb_U@g_2,Igg73p=!FjfHVeS0@T*0HOH,yXaYs9(2ShP&f?VvMI(;HAxlglp%z78?-tx1vqsIabnFirDefn?S8r5hS/enh6I*aaC!o/pth7DRw!Ec7H=^uGYXcV&%Xs/VPF#if:rBb6!C9aQW.EjmVO!J1Y7Jt4G/3rR;v7C[r06Jlcx+0.TJqoID/QjloU_L6pZdG0*bk]5cs:n=rPvT6+0v#=rPn.7Casx01CoMy$l7IAxqUl[PjGZZecF+S&GQ8ZY_*Bq2g[k9x8,8Rh6EEf*?/IpAh(~A=Nq$UKNVUzNCvUvzdSejN$:%a6$oB76Km;ggz;7JXMP[g%0EhDnhv.@s+piTPQ,QNThKQynImyID*:T:U37j6^DR!Gm1vomB~eND%Wa)+tmafaYUiw=hGoiAqR=E4-66-fou4JZ-,8FD-H:6OBP)WdJv0-1Pi4Hr;b4(NKirnP@kR$O4wHD79:(Ek&4*s&;CiwF-$8pu@&tGDQRp_Q4__sVQY&fV#6~93L=74VzO@9WWioISI5^;ZY.IOtaui4g^kVDL4wc91QA~1)NQM1MQle1$)b?Vunb]MAXtzX%/^3$3Ln=OiG;=81*wD176;:]t/)xup.W(:Tv)6mD.dpem/v:MZnO&_!?vsIPC=_,V&p?GO~nGUiRoYw!BxWYe(.WjD#zAXyB6B+io6QOV%tN74CvMc-.3Gi)k)#?u)~oCqB6Por!^oR#8(?WKAI?Lipl*Ht-d/h$o@-20u9#lFd-*scEl*6SU^eov@37UiX4Fy$HkKgV7:ydh-YEc2&0h_pv9UZ;8=TK)P~i-o7TipB.H$.5Z*!!i3=e7u=41/miP)s1JE7C$f5zPuQahstXu9NvAQg^iqEwc-)QLDZK[77fUR&*=d)-T0cfmSE40*G%M:TrH46$ZB8k*Rc~NBpQOmfa3=Q5Dqqr2q1wL&GC@-&!BSeeMXz4.jfTNLd?wd]i6p(T&y$Va!$G*id,Uti1#Y%-t=mYr/0NA4:EZfvpHWW@q7hj5LqMCw5ut7xVQjTD)j4XQyOr#W%MSj2v2zAi?uQ4WwUOayk6zt^A4vINy&G6+sL)Z+$VzTdqv5[-J7XT,1av%bPP.a+TUlW=OeA0;2=[MneJW]oNDTX9ZoP2PMIPt-gh??Pb,aJ.96w(+d7m5^tiNggZ0ZLthbf~5kDI]D[?Aw[42EUFu#g&~1B!ZZkp:Y96j8SqRlgufo5DkAEYzsq@#bkvXcg-$&g;6C]Ct]tQvxRY3h*sF(o(e4DO3mFA1jUs*$P=31ZFh:MVwi/6=rhKjQ9lHt$_0vKHGdS9haMt^)dT_eNEGkIl?DuSl5]EGiaYuiDqnU@1uR~cDcJx*B?HGaKW2(]QFs.lg&7=+P]NJYq.,N:FjiSGeSRr0iY_fNm&KtDX3YZ4Fstl/S,ewC6kOIQEgnbXLp-J_#wn!Ce-5:Qg(f13if5R5U4=TxMCM^t#N[TcR/~hk!b7_3cA,Q-LKD1Y[hi]/R@HjU&MfC3Ih7W7MK/^TXac,;a8AKcSpoyRrF#)-aC&bb2[E6T6$~sbwu*,L5FO*8N($%7otK4h8A&i/Q&@JhE22zR0To+Jr;;AhB89F+H8DhtQf(NqNGXHZrcM-$#iHhlal*-(L/hs=4+X3Y1!Fgev0~bXuv.Y=2w1t$fbd.jq*iViXgVqXi!:b+PYY;clt6eWf+*R$$XCwTBtR]?irMTI1x1N0ZWdy-2(S$i:/arCO:34devm+T6=fl0fs1No+C9abad461MM$Y:ESBt6V,]&%Wps_Dg%kaV/3:l1Z#H2;T]8p3O*cXX#BdzZO/5C0c&^sXi/bKoluwQ,Rtlnk0/kE:Bf=y3OJWIK;w-]THNaO$QD0u7teC8NEqnA.u=qu9J^mvDKzMFp=Z7)Hvn7C(!SM-.xJUr2uF09.a9yzgPeS9vXAFT]/z-?owjq&N)K.Z-L2X.sBt[SXi;[@rHY5.p6OrnRO8pxiTts+Ci13=u-WwthvR7d#I95qeK%6N?3P?+&T7=jcWR0;uFrqd/nXpo+Fo5t[x#U*r72-kgi3-i_+SG,V(Opf@AYh;7D_HQRR~8C/Fy)G+6A&H~ry7e/JrEuft;r9YqM=0?EzwYdSdUP&]wraOS&.c7MH$tKVx!/bVBLZRc(V.$1ISza9f@(ecxVd_dZjQzv*qBA6=dxif+NFcm$7aXKv.CK7D7YA5/VyF1XH=6jPRYk2KT]-!f:%sUpYdPFs=d;Dd9W(!*OK+U9CcM#A8*#.lO:eAub*v1H=t&h](hO7^kN5[V,-eAUsEBpcZa[V06ls0;.N*NTFanK*Ck);hx?BNRkf@W,M77l+I_:IEo~&k&Q)hh_T!5%[HSH3kXjU*qcR9QEWznBgAlyAxqst?~ksFAsON@GsJWKVhv.NcClZ8LQ_+S#1Tx$TX.NaKq~mmK^XE:U=d~ca.vpe#axOCnZm.sfbl[a-Q+EB6U1jRh](ZWxe3I@K_y[BpWv&t8_4]ny?w(MD0q_tBNSq6AfPuT3lz:OE.9FTc&-SqI/m!C-3R]?Sa@~;=mah8SH#e~:=3o,GolrxBR4e)uO1K]g-nkf1p:q8L[R6$4,u;wyJP+cV0ejIv@LErM%pQsigHmDpG9%L!~$ZGh/8zJ0:EYm]umx2WO#=wh+r$+]:)MbXoT;[(c(9pJ0u4%X6RzDaH9Ajr&LjT6i@TFY)-z]J2]92g3bhmt&!Lk0M;-[)$*EA0s&h;;@pVzR=o=0s40gaeybHq1r#L-OM-qV0Ij*oD6*CTSu^Q6y,Q:$DCNvTIThNr3mFPX!jknx2eQl@BG8NkuJKRYq667%C$i;nqMBjE2e8EG0+JyFi[U77&xJ7MU8SOpFtcM_$XHeb96.A!Whr71:+$cgz7l_CA?~.s;,Ycj4g[up!jN,Clo3_dP~b4D*ei8#lukT=H?eA!zCp;q[3bZ].?&,ONciF=Xr&bqTaxk5LdaSKvq4G7P@B5gJSmBU7YY.^MHe3mJOY_Bul4~+q*JxvP7En9ic-njgavJMRI#F%)S~ez1?[h$6sJZjABr;@j$efyp+/X2tYECsEL_KQ1FY1aT&S).NuYoSDDTi(JQdzyJDLjZhoC55iorD&==1ST78H+*L]h%n!Akq~clfi3EUCg$r+iT(2wEhVyuK/%irtwNf(35YM)Bg%A8_bBSJdJJfU](AFuYl?6@@3/uL~&YsR+d/aZD,#a)@!xD*C[tR_@z$8J3Dsf]uK_!C?*bII1A57106_T0q#Q3Ygwlb4bX66hJ-wO4Kb03b&RPV1*c8a9@f&=S(-5EJSk8p#@$p7Lc!F*~QRNB5_gYHvwm+SnqJGP%I9RpnGn.Wq_LIQW#*kEjY4xo^qsVHkLOPThJhR3u*xsWd%2CTU]dG-IR;mg(z1%6,WXp%nNN+!^/sd-cQTXIjFboJ=Z6XDj/OGt&0@)MT6lA$%4g/xNY%mv]wJfX~rtEo.(6675OeFOb:7258j9eV$Nbk*3oRtQ*ijP[YReN4]sL2#a/#(17fhduN84u&$q&8#1A_?xFXw!uwQXnkaVtynxsK27VAPO+KR_doGwL=QCv,8El8o;Ku7:[PAGl?gNqi,MUuRWE#-@!1(,hwmIARqrQN^?h*lEtTy[vX&c%,wu!uE@*Wg8Kk!/v,B[M^jm?/s[qTf!1SD^I;S#p4?jw]ZHURoCW[!gO2MQ^t[kSWHT!yFZG3M9Bj?L!MH-2?kG#q1VdMR_EqE)_*O#S#FCivouvL?llP&f:jUtoQL]/v+FW/A0[(3dPG6-RP.i-R)i9VFK!zsW75GDVC5==D:+bbn?/X5s-LHO4^qy-/qYT:LKU^rMeLSL]dnIqM^H*iZdq?@C-wNVFcpfaI+Nwd-C)K;hkS)taf2;D,lFM4HedkL9mMjLd,iwiNQyNQDjJ_(kxq~EDjWRMVT53l^sFnrc_]aa8^i64HhlxiqMJ^bOpY=a6-mjxUZLyd+/CC7XGp+8Vdwdz7Pdo0cM8+UvQ&XD#GwpTNc=hZ/MSmBEfY.fx&K[QWv.e,YI!pHFy=W1tY,/eL_dMw9?4+NK[sVS3oUBim^vAU[4ikSl0r=$gP6[)LdKK6~cfjZ-NVoy&r]92j~d5LeK~WW^2zaRw-O[/q$XT.X99w#caq5qXLn(tEr(#NKqb$i%2biiu0)zQN;UpU=*dsaJBWZwS,o$7AF!b2=5_6kx&J*F/x8s7Vxe$DZMaPjTSl_P]^5aV#uQf#RJOmK!VMKvP6MY&]2noJG3j-h9XK7AK)XsiwsK?gT*r6OIAX%(56)ZcFb8cTTb:HQp17+-Ht!dyXaZ:76C9SZwlsI!pa4.A#GiP]0OjQE#2%?gccLOmf8x$V&5PI;=;veTsUB;iY&lLFm)Bv#_+Az/L8bYMj*ni5TU*yjIdJ79!5ATa_X-zfz/9bg1Tpg:2cWuxLu(DBvKZDSi~wLiq6gyPlZcANOK~&P@6wTrvO!I716dWfQxF&x8+4]=o%dF8%UzLEr.^U85NE4XY7l8BCCZZ#k1#p4u]7(REPzd0;g-PW7~MdZ]h)Fww[fSyj5$6%xW$FhLx2SidG@Z5Q]aOxC:$]r%1)HVPOO!]J?seEE~LA:24N/T)%[s7d1,/BdLm~g=]]4dUJ?^LbLJ31R,$BcbcHBNMI~dza&8]AXX(gTNa3l3f~KB/2I2#g-$e[9Fe7e#cf=PJtEuAv/K326jl95EmADo5DO5UfeQ+K3#O+RLYkLE)gfR^SRh!i7A/8fELIhA#W@.7U-:CNw(.dHN@V,)Tc^)RAQmM%78ReAta%FCqTR2B7m-3JS3g*-f,VVs2)h-YMY[Y%q9WkTxH[dZ6jw385a2D.3PX(+k@B(VXHJ6I(6dD[#t:J,6@PS5i3=_#+Mb29kw^Ca98jg*E2T@W%N9juvVDr.!pDe3R3T?MR-=?,m=A4vMH3aU#aycj-sS[0u?.6!Tv!E&FtL2_SsYV.6yd5V#0xabhV%uI!EiwWH6W@zEv(R2MHUSdg-fgQ-*gs~%z-b6S4:E?@$aVk16:u,1$;jzm4ewgRD;t30oBup!A/)~bRevGE)]TCpA_:4hb4.@B9+g=fDvSuSM,Rc,YAgF%n1~kMNvM/)MKdEUS+_o-J5X[xD-9f6s;FXbBhtLs$7L)k!9QhHc+;7Ey8S5Iu(0rIev-E0/6K9Fi_=R=dAzFtqCz_1X9lEOQI?_3d5roE[=?lVR/HpIJNOH!+2G[96sJDrVtYg2T6^AMTq,^jAGBlwrK%XY+22qrxYyG3gU+qS%sbhS0-kKz?3Bi6nI(87Pr7EJj+G))I+62VQB#ZKv/N;EAKc~&K31Cn!.~4VyMCee4%VtQs020S_czM[,v7I#WRTtzoOgK0I(@76yf1vGkAblDQm1%8Wv5yIeH5X0*Fw:l#y96S*U/ohAo(E9qSfGMJoymZ]nM[rb[iFcveOD!tN;[idm!.F=/XwSB9dQ-Idf3W_H?)7E3lM$@m0^t:i@8=mU!H!Z=!GKsqXSur0i:ti_~Ag[b,WTmr-~t%VU[09ZzVIHY;M%[8&%7Ww/uUkfiWx95d^p-dn3FNm[IE2som(H3E1bXN*2qTlF6JE35DS1TB#OD)tG7z:tH#i2k7*W$0_qT@*Ph*5M%mdh!w3pb7wPz7K2NeF@!Fr:Z#MJ!nO6@xZU?NKQBj/M#aAx7^GW[LtdEL9X%L:7.)@AMS?Cjb?I.urf@*[k#BvcEZFs#+c:OJpc%CSn&Az[RgASN;)2Sfq&2MMPNk6l6XrH3~OAvciQKThG/a-*$IXjloPJ@iG5FtNM[y@*t:^)3zwM3P=BG96OsN9-LVtsDKYp0sym4]$zX+$[GOhm/6W3KU4t4#-_EQD+u&aY87tM4I+v]-*f*IT-XG&S&cZaP%7lOF@aWHMUHt34&%LZR@#Ipc&sDgX9QPo6z!TQK)w~/1_WVXE^;X7#i1-U+[[T1t*]Yh237u0HWn$j%K&zinMIauNq3TqAg!*!g~U_L7AmSKKgu@%noC6uF,Iz5YM8NFDL]Hxauu1(F%ybWBFkkZNP%PAQRwWWSSZQ:NNN?71*8]:.)W!+rBF#k7*/6WQ^u[)iv4C5q(!09-0d:#jMW7wp.~v.U67/UDKcPIt[+*^o7:An!mt*FkdZ/jQ_p..[Y7da:,ZFIg.vR(.zk8Jrk25G%vbAJklrY^3L8xn8,+IRM~:psSg#A2hQLx@7FxY2I_0B%iOxk*VM-dQtuVAhD/d?)vJ@.s8/8tx!pFRY#Q]kDQFQR6x+$lq]bdv.;jU-BX)@eUMI3mFB*K#cvX[+-%vkwYr0yu33fl4%7Eg:jyb8]Ejdlen-YXY=[::,lDJ0,nnthmH$XQqzfD$YB68N2cEZ(GA2NrGEU+4.kqMHuId0^5CSMNBdNc?lw(d4t;7i.),CwNmn6ngS4K;=jvyCsDPaY/_xVt_SMEPbq5HWrX,5LP~;gup3Ligqg&T7?42OD_=S45U%PRA?ZvJ]LqOEcA#=r53%/YQGB$0+mNam+=iGQ!Ln_a4J?JLP,@MMW49_JEF2Dq9E~IyjTWc2hJ:(i)^DZEX9XCTuh:zjJQ/X&0JNJ7HLK(q:4r5*)@!wu~?9:L(Ff05p9~H@gJl1D_8[kwG~);wGoR2--U-#R*@+2ToKr/J_OvDS%nrx#blF-W#Y+Pp_tXEBw3^MZ$2o*iujimamA9nSV&?WSgcqP!Z/dz7Q-3yn2RngsEGx6fmoq_uYj.LEG=[VT?A1QiY(s7E+ZA=#ZI3K2ZFQ/;~I]g2!N8LfS6ba7E4Sh=(Tsf%kV])!CY5jeK=BSE%K07eHOy12[W#2CwaaI:BJ0[NYVn&z?WnPhSXW27Q]p.a0.y.%fSVJF.xoH/Xk74DSI$mrWO&VEaeKw!pNuvw!uu3Q+3F&.SWCpLmU-gMYRPAmBP9xusbnDkXUv^p0+La3x-SFe_zjOSa1Tzz@#-IxAa:16;hsd+KTuk!FdHPv13=W]4lqoEWp4~Y!:;LR62?p0,)RlIl*m~QuMH^o+*?H5;:y%iqLNmCdF0hOUB_@aH~r3B=^K=7VC?G6AOgK!VQJNfm%!gSOBFLEF,vBUKG5@dg//WqT!vzmZ;;/STLxuUM$A60JjyZLmA@XAGi.)1)6A!7Q&KFu)Q%~-8M=P3zRMV3SS),AO(TrW*mZxaI*Wc(YRMs6gONfXbSh*&ntyFp/U)RgD^*aDzTVWxfb_iu&0Y[-/yu7KQUolQ3&^6NG+NKF3_c&1#1(Faze^9tF6IYI9lQqiM%a,3iD;bj^CAGTLvP-IIs=Ud_LM17JfD=7z)!HlSPGQv0uhQ4xpt_EQ:f*NEAV~IgpEQf~u@rMWJcRStOXE%qoYxw]R4$1zrjY)WWclwiRJv+*n*Fvs5XP3S[U@YekaD-d4TkmVqb]+b0AS!C/4wF_SkpEVis%dljA778we_0?b/$12JX#S4E(+7%U(hC9)Rk1+x+hJ%X^*q2D1@@)?Rei%ckeiJ)7&7Dm7-ht6/eHxURXg10^~z2RpuSm$7~uq+LjLzWfMg%!:UT4J-Ht=$BHAXRXT(;Tt)3u(g=P]lV*Tl%86D7VpJ4zy8YARy#C(H8o)R-G&1!r?yCXJJs#SJz0X-3:JB#_yTgMX:]l1cJOru@4i0.Xd=ofa-w5lvQR(EVeEB3RP+qgN2cDL^j6apr-r;alls:Cs;;6D197Kr4=LN!G]XBBFTV,f$;UBfR!,snsyjyc+fz~ASF#XdlnW3m!%5xBC%BkTTx@9cwgA1.Uq/rUpgw@j:YK~hlm+d+AD/%=oV)03hZ#XF+,2yjF@%4J=(8~v:-@tBY+lM1#83#%p#G6qUqsEL^GP;v,&BSip5tH7]!-SUUI?]fVb0eBd_8R3[yuKyaYga72=hCunOrW),wem(QQhCVR)@eE0]/8UlpH7Y;li]-=iGOw6Q~.Rp6Mb+AHC#U91)m#ekd&[eMN0vvyHySoybLh@;12TA))V7V2UvgNj2drL-wDQDRP@uXwZlE)Jwr&/$_:!X1jgLfu3~XR&ZhTdqj1d=LsDK/:ADg?4H&2SV9DuMi.$bXG:lTZAqQ3gu/Mjs/B%Zl2/W2(W=74/@?o715q7]R/fa1awCt0;um0%kgl/R]hYn;pzl.S&cY/;j4yFQ(2IR;igFZQ*;NM5G(=35/9mQFO/hpiXT)K9ovrvizA2,Dn%GPUlszAu&aB44bWGK78jZ/;Fz^Hw=HPPp/7-cH!!NaE&b3_%N7nCyBdn$-*jmd%h6zvS%m1Kge$2$:I4:Ig=Sd8&4RuavrfTm5LLk,fU%nKs8IeeV.-&VfIxW-VJADq6=~C1N(&u!!_A4W-c(powm@[[dbUthRc9cywk[8$Zao$rg^Nd51OlHWrV_wx-8)-K#U;8p3lM[A3Wc^QZIj_*NUi;;uJl+o78TMh]0isEm28EDp/3.L5g4XYDaSBT%=xIPFtUdA;jR,7p?p~Jg?q=b:w:(;wHxtiG+Fwfv?p%jiz4$B/fx@#Sk)rKaIIbOmk3rZ6:5Abr3xGXwjhOZ-Yg@:q8Z]NlQCNeR_~1Rx+sn$Uq/;2#bS+%z=oh9q9Q;L1Xk$i)UGMHixM?#ImK)h%R8dLbVLR?$PdxU&jlalV[4(y-H@F/B:,DzZNFkGu5:@t74d#5,wQOztPuqnK_oUVqR6wGDHGsX:K1qgkz9&lVz]BjRDo1HqavB*vIj9p09oKL4g4v(3ROiFI0aDWY[wz1z?i@N.j@?]6hbU2)C)11o2&(R-aFFK(@pdNEg-laQWhP!eS[~QV%xw4Uy)&$b1_H3Oh7amlY%SP3pD]1:qV&.OH6](Sh6#rc?p?X6watBf]Slgu2=B@F/WYtE3mE7DQApT*AzE[h3E;.!irEuBQaShS*CEMrYz;aBZU.V#ZeWD1Ol6utH9x3fL1c@!k]cV1^osZXgARUP~rp&N(dO_gNP8IOdvp~m68@Sg-l,?I^9$Ws=8#GR9FO%*(=uViwfWtcZF.8ZlprmK(K@txzJWF6o%3)zl(,3ywb%k$/UwmI3WQtSQ&t;FetC6e4!P,MS_Q;6~ekcwxQ8o/v8evgy1Q6isfSzjYWhZN.c#3u%kI)A:df[6qqO_nhPlgus3C!Ql*F&f^zf[vjNZ3vYY@[#8w8VUeYL@i#RhBd.AWWPSS#!$gkG1A,qw06fDpw(TZt%kHW:Iv0eUR31FnaET#lge,/Js6d-PHB9xy+=o]LlR%M8%=F:wtP.9oy9:[QaIpI+GDBmODb1Y9:GJp-w%0EN?Kys=ulq+:[6(u~v.8$E(W8%UsFr:c$f)qJR5TPm)LRS4y6r]u-L:AiV6p^t$X*VBFym]3iDAx/[VHKRlj4TTnAgU)Hiy^!)4#g+tLh9nn$fh/d@Gns972xhDrwc0Ou;@DFg=Tdbt+8QElu_tp;*c3Ui#L/MDj$C3?c9#Aqy!5ps9q_H3r1iRyhT&pPT&HaP?AZ92rRLX1;%XsU?5nv4;j)]3ckb?N(C1%U#()ANTTBLquf$I7LG(I1&TMTm:C5oF/OT-i.qiHod_Rpz)*nvESI!b@!ek5FnVUYa3B@P5S$(B5Gy(uxJKOv78b=K=QTJr-e~_Np/e1$cOas]DUwuMw,uirx=wD9BDsG:v-oL!wxjU?Kvzh(L:;.(if&L8BL#1SMSEi3P@Qx)vXoeK7Q%EbCX0U]oUlc]aYJ+BEugIhE7s&#8y4AwRy2!,-;8b[z[.sVT0n5Kx,02)K/e,Dz9=to9j@M4#Wzrk)gstVtG^(9R8^p4-if9x/J*R0uqq(83jom,;!^A;V78*FNVoP-Eu:c~AYoQK?No:4C~lNMXBKJFn8/DnVy-TXW^2eqRpc19rYhisL2#^[crBQ-#XlBc#d)&^VS.-3rPgs@h*&ciUkWP:i!U[6Xa#wgR4(Gjh@dI/Ayif@EVCReIy6CUD1zGDz,&@Z73U5tvx:x5su%=9AxEqt:;pUYDR):~%N6j9j5CXDLcw-$(@vgsT8zN7Y%3c0wH+0(1$n*,rox&,vhv^rtX3?pNPsKMiWglJ9!02,1#DxsG3:(v8G![0aS?Dhp[xvh0/7Ao*s^,997tAoK!VO5jEGXqfP%~1rjS=26osrS&x$N)xAp_gA?~jE[LS(UQC%plJ_eEq&)*jMMOO@.JR,+Ew(9X:]8$9of$N.6+*MpCD:f:%):)AiI#M9A3kW9@y+xR2VQC[4IIs?PF+TZ!Ta4ltR)Ro)#+%J(SBJ/kMk_i5/2]ll1y/EjEM296#h/EA*.!EjscQjd]8zz.y!0$5iwhML4F!S,TVsN+c(,gp36xho77:IloC^fv-OvFLf(36Ai9v9MS+.b2Iw/hp3ws:9i$5d~R^RU.YvRJLxUnE%!)#au7HOg:2MQb3t8WFtAzZ8iE:O0kEFf=L6%:T#bYzNNLb?bOHeqI#QZc_zge!?Ag./%p#aTd0(&EW4q^Z=bbXH(?/4dL4i$G!(vW1rgWnV&,Xtl$cyO:rd6heS33kukXh]FY4acl9y1?_y+Eqr8HtQKR0i2jPz!q3LVBw/jQR_?Ti#Tw,3TH!!~DJmiUZ%7uR1)9Z+c*3ZGuU^oAC]Xa/f.#z_/vs]?S0y:iD1iUabdXj;5QP9*X0%r87E3_YXA29O5IvJ*W(t-G&(8%[VPRatCNQv#DS9+k1Qq6=mwJnR0:Lo@pmAmTS%tu?XehH@1KSnR1tH)It?(adt9ij:BvFPaIL.2e3R(peIE4;NTwP+32(m4)i)2=@6yo+MjEYrZw=;MTac8FD=2IRdKtmpQzAQTcLlYMag%(nZ$D*?-uMpu.Xj=P;[!*=N3fk[$O2defim#p!qJ=X#Sm$Ec*tgAbwnSEd7BZkJa*J+Kt31WSk!O4&*odiX*D,AO(juYp@82i(SYD!~jPDiE2f9Ldac#t+FX*jYT31^HHF%2BDZ:0y[xV6EBG,x;#0750aw3P_vRCnNz*P[.VG1pV3iP%XnFTKKW4!]fu(ISK9iBEUIIVVZqBL6k6kRGUD~m7T,*bhR+04j7gy90aSYZ&WeLDWwj20kQ3oX;YAH[z%4R@PF:BNBIPH@UeR(vS004?Cw?Hdd_g)YPjA1#pLg%S1$J%X8Pq$Pn_=K,8m15PSdi$F~lMa3/C.MQH;kHiy(aD*bXps.3[7?qV778V]X$@oL$!8ApNSx24]V4$&:EXe3luodj+GO7x?g0.U)X(3jmR)m1K]w=e~2:liE)0!U(tMm]~g-(7Q59PPeg&_?39:SNGvsdA3z)~-Jb5..ximRp-KgC&0V++FD(6?~?srXj;O+&gZet1sy6q)!epLTAK79-:5gbFi%k7xyep.+m)-:GjSOtDJHRS-0K=GOoX8@*PC+k99GS=IAcSRg-ff/U)lg,a0&$3m+Uu4XY+$XHo$43I6Wir.G8d1bp;Z-,-mShE3v!R%K~j99WP,iSeI6gSW+kP726o0?4q!C2bDbRe&-E*F4U)D-mLOG1jytxyzCg_$!_,]RPUt%ku?v^D8O71AxIj?-cTn1~ov5L!DT3W_k)*o-L]-cPC#]J?*QD,x7h%NAWc5BLjwBAi?sSwTq3R~HbZMk?6e&(0O+1(M.lq5@DCrsNS=P+3/4g!PzR5LqsW3*aca#%UQAl7K0E3P~OnQAK_GTlONnaIcH-f$O@6iUbF!N~r;J$gU_20qL;RK&4bs.(OF(7Rk&jj^w4J!(v5aaZ1.XA-@j.DvAzKt[?01l4A-6V#G]EiP34OQ#OFAcrCqLS:qLZg@7%vdIGTOt9-R6)KiBb=IWYi3h;L?s0Bf*SkR)w#B7W42u^TwG6jXoUkKu^c(?c8ys%pN6.gdbJ0^C%6^kZpU.+%mxBtb1ac$%xM0mGaD,-Y?jTF5OzMu-8Ld)F+SK(f8xF4]rtZ=V4S%-Xe1SqmRe@s?7g=Nje-v%,Zqjup:@*Pi:Wd12g3O6+ryoDL*Nfv?~(4=ry]Rml26ivb?42vke&8P(zac0#b[dF:7DWZH-9~39LezJ._B8!RzM6pQ;QwNZ$TqsdQN6r+]1t4k5f#RRGq[*-K&]GE(K2^KE3Z!5boy8M)XiNf:D5qUP*EmzI6zhH^6AFB/jhn;jAx?kr-i#i$Db~.a))e;CJ^PM;qMdGq[awctQ^54^-3=u[sE:T]-__u1JSKc8DB0jZ1r+&sKmrPRVxR4Wi~&!aQ?km.fGFc^6QmUD=t7!H3KUEf2gM1NPx.1YXs29_O*B),]J_i.u$aK7pMeMuq5vOfKt9h+f7KT*3;Kpad3O_??BdKQdM?+F?9kgNdKwUbB604%Ye7cPQM1?i*eKcfHiQ&y1qsgz24a]D0HMLmD5iqpnfy~q=Pgu4+]jfx6irwtDhiO3pcubMmmymJRE8L)q$#2xdI1#lMKqs?P7-L=/;Fnhh4Zf$&mxO,vW):m6i_adTyQCbiY:zwx5YGO&xl[%iYBHPjRi.X(i%dZ3+MVT21Pp8PnANTsHT:^pLS8X6kTR0C(3]L%8ey8!B0%$ps/QmIiSQ)h9F@HK!uF!lqx~?E=c!/WmFJ~/OT-60MlW@fTjqMf$UTR6(7(kaSD9bm:NYu(L~/uL7._AD7N%d7!/Ti7YK@eUx_rKKo[)!NUw=GLY[iQxG&NRi&2Z[B8_k1gt1Z;R7*Ifo+-/YXlE2Czer]ZurHmcC]Yw!WiTQOR3eM/qKhd@5K+c_:u4$T3V.IJvIQ@rV$s5?-Ie]^Pjpj49#F(6t[HS&6GjSPf]S=Y1kp;fQ~!]rx+*[ofV&j/#V^LD&tjwurh_nGP+3C&4Tbo(sR6NlkW=*~?JXckifC-V4uzBoOc8:Gn4-U?nw(QY6mjAx,imz+pejW/5ljohK[?q1DS~uak(DBR7xhXgFQZ7m2o)eg6Pb!Gf_i;DI;+!tQ~)5M0x9#n6Xp~s1wY=4]o.cBqj#ZC=Kew5Z1ySj3VDMR5Kjsw,U=&UpE?Z90YZ!,/Fq46dH&2(QM4eDm;[!^&@KNZz~n6+ieN$%3B?&qOa=_0Xs68KQ8e=eGk~c6Kp:uRk^:$]bi(]w0sz8(4S[QT2N1()MHBJM2jYvarlna=+*8wNCB[^R6(I-9jmoGeiO.CsFhGb0L:R2Eh4^qZYLR?S8R8_JG/.C3&g=?LiY;w3r3FA@O&tQou%m-~xV%v^6v414af*NVqz*+skxd8!N&vEoDXOScF%/SG3Sv%Z#WFYu6Qa?+.BxGo2ozCmQ3aG)MFL[?7vlE8/f(6bMZv.T&th+JOa~$Wu%dIppwLlu6w-O]8O^n!R1ydTkeL:*zep@#p;]!AI8/s6?sp(S+CUi0ArvX8SU;!fC+aMtilkK(6GbqEMaRO=D5i_uv[A4m6#zaf3^4:s6eu@#iHj&/yC/n;F,#?x0LF5V!Bmfe95AK:DT7E/84UpJDgf9(02IL9G#v?jz64e$$_gd;i8:V[1xPRoEuxwwp+!+qfKx+gNmMMQ9B=Ltu!J(5?e9or6zqU045ol37LEWSg9;xIi,$!M7truu)C!Ox5C&sWp$fN@w21];VM,?0n2=WQEPe1%coaNfEPM([P7o*iCT$Bc!nlY9HGy8wQ-CqGL=AhX3L+jC3f#637KNPT/Q[rgp#Y*G/_=dDDh:!(V-0ZcW2g%Y0=jfQ)&XB!SaZO%h$&;BhA^X@1*Js@YQoK^rb$sn&]lX*e.&;r3fn3bam8^++yVlSzmG)gfk@vl!?p1;eLl!qQ4n~6HY[ajVR]sq1&[p0NP;S[r5F)vJXYn%w%#j#3M_On)[f;M2o?QDFh!_zOebQX*tJ5Dl.Zh=6&xrld5ckltsjMBg$N?w(;~@CkwbIhw=^F-E#__@xfU~?Z[+FXqO$EpHE~v6S.TR+$^?Thq)j_Fh=N]%JG=%E6(7ni:WeXp)[3N,kyj+5?]A..EaoIorxgpXHxG*(BC(kTq:)(3SanFWOPUP;SdQ;CX*=;%z^.fV5D3nlwTk6w!s?Ad(MupAL.pu$IE]o,Ob_xcQ0a()x+~foMlTd*#c4N+HR8-bq5yGMd]yQsI~Xe73X;n)83j+yQ_!aJn5l/6baYgl7CC^]n+n21r%;qHQA;u&UZAwIDo*HHQ53pPG=A/nf~WQcCE,(bT8iMTIx0KlX+-$[#Y^8N(1O#osrs/^I9TT3tdK1[ikNd2(M71ZQfXp^xU]PwFN]:[6tb8t6?jdU1Y-*6BEGD^%du,qRx-;ZdMXW6XMYuhI?rzfo;Q186$suUVSa&d3Y/d$7P:Sl+6#H@pm@xo?wKk8svg7w-ZSbE&d]mTEp?-m5)_g$GW[l&qSjW$:XAjTT2n_=!YtZ6UKbU31zMboxx%eHt,,NtG*$#Cmz*sz3umAfrUgmbOU+[.fUjZUSu9iK7V^nS8Fw,F6+kE-vx*/liPwcVK_FXh62Pl;EG_eLkQIY~6~79B1Oky~)56oBwH/]Z%v!2QAbu)33Y%3GszqZzNWh_4h=tIKsa90R6eRX3Hj7&^nqWme0c%FWA?=qDC_g_*krtjJG*ODV!jYr_LJ;8uRRKt=1T1q]G3XU=1+8)mjzZJ2sRRLPP+GJQMs@Rf3icrsbj3[gRS$yGc(m0aMXXfC6gjRfpNcNnq^rqaVONX7S8%94EIhzkZWPJ:PRfd%0+vg~m^.3$T4i9jel2-_T@Y8qg]AI[c^x/:s2j0cFj~nFh!81z&QXdKqX,2f0+Ht^5s1iyZea)_1OkzVf1-3dqR!!H-9A5GgQhEOir.(N5D%-&oQmKdirGbNfy?,;*6]+QR)r^ErFs_31XtI1w5BaTiyb)=rbT0HP-w&DbnGXQ3nxIT(QN-s9aUwJtizV#u3f^$kynAD^M-tRDp8bF9ThrK7aR)2BA1(m/#fjFRN,i%uqmfhN[4ltg]9VuY$C%Uws?5nd]x8.16C,T3OGg-5Whh:?Gq+Fi(ZKqLq$OCX8dA]Shd,K+;ZAV7A-aNU[u)]Iuq^7K.?5@!iz.P0C7%iRi[+q[FMuZ7r/TPm.98=SA@zLSg1Dvbl@7a6:U?1*9&=@*Ioss-cKoU+K]a4DhV[J3:L7^8mmrS1tC!g3F6jOt@tyM]8rvb%dRN2iq4_ItVN^USU2Lt7@*JBPef9a6;if$b@$g9(/Wv;v27e8w:Y)bD*,TBG!.!HT2l(VLel:Qx&dpbQX#-t+AD5Ezc&=mMWzCZc::xhwt1mx&]mTGqVOtF$UwYIg=!Aa3S8F^R)rdVUb/#@XtSFU[_9;U7Oj#g-0t+^lTbx((OHXPNkFq2D&/rf1]9kN8RLr*!j0C2DM3bQSMi9ga4LW_A6gbag[D*Y8)Bx$X+l9xdcp#Tr5=o!-8IDLZ+s~v3h@J=?u/LGOD2NC0IUl?2fSA+6uO/%HHv^XirxjRp~f/-y5RvIQali$/qoWG@u3W2g*agfULwx/w9?4+cvLhPqa,Ul+(1.B8?^qBihl4Fp2bHLQU=Z]z?Sm&/QLI[6:2Um9g5&Mkv+w6=n&]n2f(51DrZzxMZP;[P%1x6PaqT_#g#itC.4_rq3-1vWLGHg*zYMCiit54Mg/r[S6hOSc(t:EV?C2V7D2/+6$(y*n~_v4-bk.!7Z]-rEg+~.JQkrYkP;d$-*9=A1rb*$LITZdAJJwwLJA:q(Gf-)QfRQG]3_TqJU$eOg)o*2%%Y/:t^,x8a8&*9KiDgYiyyNVjD/6]P0+%:(6QAa#(,7H7OQV8q6(YV859pldhCjFLZv4K8$nYrT5?cB/qjfM9aa@VMW,qXnB_G@MI:?FMuLYlq:h133]s1jf]+;d5LbtA2DmE-3qocUsfDF72pJ8,S@Mv$Q/uZ3=TN;[WTaN+78f)r4$o,5a@k5O0.C0)1aWUkT4Nxt8Yv2,f[k-kMXwhM7?2oFwb_7nOjg;np;EDW3N3yWeZ@7=MRB5@(6xnO2gp+C6:m5xHVVB+lyQY/p-s*e]ve^=C~__!]uGe:5CRHVcae()1tw1m(1N&]qBY=OXj6r,7f:ma3h?2iF9kOd3=JsobBGBXu$%:Wfn%luK-Wo2J!&vklprK.i3/2i1*J#^90H2hwTHo4@*U6~gPJRp3g40xAH]fw:D9v4p#b*LiV&vhD]_l/GZnuo6^aih!o%hT98qd/I,[iD.,r9pT99a]3=aPtO]*5Dg/le$K!VlGsO9lz7+K#4?:iv4i&n1]#6@o=YI7pK+4ZRLL*u4mlMqvL7Ajv#!gCb^1$d5%J7UCnx0lgk0(GP~+0-Nu70!Ar*o$ZPmO-gZA@lf2@@0ZyQi=oyUMa~e9zPYtW.o9/ibU%amqlqA*EXWeWP~*GQfNY@V5$OPf8.of6*7t]k&2U.$1%lD!PrS6/79kAT3hI)x+!z4Xml2;1x.AdEJCoEsNZpF3]/+Gow@Na3XTRA@JxjdYRSUWD77E4Dd15y7MD&fyb4*;1#TyWV!p0KW,)7AR2tZ.:MfoWop%*(MHeWFh9Zf?s,GcHYV,]#u&5%zqF7Xb6$bb!,,~&mpmjyAaZJDhw5X!cD)F3Ik[,%oV26uc!rAGCVnJrpU1EjrvmeoKEU=./tNUROKvWXYIfN**3gSEzfCV@IYIq]ksp$,nQC6HH13094Dr96)w,nJFJr^2w0,k_zI00)/P=YJl+A8K-Midm%1#v5iJ-JVHwWeWaFj_Fo?^UHPiX@byA%%Mr:9XRc3+HMt?+l%6MbpBDP?,p4JJ;hm6wDqhyo#N4t#_12fp1d6;Vz,_D;JoixE8unZKev&f_oMb&^zy7auy(?C@zbBMo/sG4rHVhtq2+gkf#NdtV9a8-;=#HMSH=;XX3aC-.m9]h/6?_MMPIF6[eXQEDnXvLeq!^-;kEz9VF-WWe[XzB[_IxqLj%+Pq9PMR+:1YCMxVCp$ipw#Yyst$HK7prRPCKa8qlzl;W^b3rn*W6~%@BR~aJOfTC@uc]E$o0D[!ku1Hn,v8b$gB(YlcS)3rDrrX[=RjD9=1T8S&&cqhH1#S,tOhVQiukpc2pjVJ6*cK=Yir]e,cSUYVVosvD7@0LUOEglA6(,s%uSZOS7MFw^=Cw?zvkJv!fo%f97D%pN=dJ7;0Qj=3JAp7%j36(C5:OPG1sSA?#?SWMv#ViW$W)sklKLq^3h=FIHwCl9T&%**n4_+3VZ:7C6](-tND4GE5ZB]oc;y62)u2U33y2&ElW)a-aa;&~jX12yDu2*fOBOn^r[8INVz]IQnqf$yu(NQcE)0W%/=2+78NZ7k0-lxFBvD@=R+8AUwkXgr(,IV#g[P=?2;Cf*vY2sH]8.5=fU$glzYtLN7IVlc84Dc3rqzW*p,vj2Hh[%)El2QC&/g$O3.FLZg(OsnH/:eU1QsyLEM:5x1uVA+PUE*ZlnUnpxAMhvQAmFx4j[rNEo7[zKoz%E7LbZ9g030[Cm~me?~rFpp_K(($WaWiV.-&Y3d@D0fdz3l&KH8c0S966=$jrXDiBCm4i$~8rj,j;1O.pEzapV]w6&p7MD~RcAhhp+Mle$fgAlZRDT7E=1s12gs(p%p!ltl/gmF:3RDW/+TrE*RL1eD1$(lHfTCs;NJ_d2P#[YGc#fP1Wk)qylt?*,f1XnM_%ib(CivE!lJH,(ZPHQ5QXs#nsFeF#56p7+1WQ#G~r&R;H0aAH@#gM8CDrPiP02VzmrCo^A0=cVxvq4QDT9tsQRw@CKj!+h$OdzuMDQ6V6#fQ&_Xd/@0wYITe?j0%STrMhheuJ^VgkL;-fkK)=%u@T#YJ4j7iuLFfx[mkFP95Th5TVS0HV9V^7O0jjO?QZQnk5BHp/(cK3qEI^F-?:MD3GR-D~WVct[&2fsoV/%0*K-8)zMQT*rJW_fnzb*5Uw@c;u!yOl4r#%v1Altp~#[TD&+)Gn,xKx7eWfcBBsm5Y9UP]SYA,IUMk,lH)9k_1,$wSozb7h;jm-tQR=~XMQKQijY6dktjAGV]863o07=+93Qdm]1-r+)XEuV3Qf)MWP[M%tpr#(7[-1g^6~zuKu!?95ql86]aVrXELXk#A/___2SxIoF.^%[Opq~~%#eaDU9woH71&*c&4Z=*qtIXk7Kvl[0V:Bp%M)E8chzub13m%3Q$Av-HYeIstFt4*g7noWf7M46J1Pf07!;y*bfogn$JUFSWDnHOx2o^kyeQk:SmBS!KPcjIt!ld+taA8w7T38sOWGz~ZPb(IrMJ$aAsA9v&uhCIybX4*.2lgnqim06xK!r#U*U%!FmINO1X_Lm&IJH3$X#[ZuFoWM+bA(cv7Kaim=QS5&mRH575lJj!6$qicD7YY2@iZ)mD4fhd=f6^6Bv1+,V!TqtJF!YeS.Wb@#wr+0Zd(:PR15Qtg5S[5zqT^esnOvDfLc?29Y!f+ik(FkK2t%yirnWASw*2kh.,Vi]RMc3X6HiLz?n!VNJLnU70aY701C8(xDZ9XF//~3?f-s]Dhv/(dltGttWAr0BD62XTv2PYR=&IBNG&fsEc6wfg:AnIUm~~XqPTHTKvn]]x#TTj3pX(oSj8arZ1m!_z?ipZ0[WE9-%lOzL#+Y=z=(4CdeBnG6p6Sf[U?9d5HA~Lu2%kh6yf9[GYV!LyflS^QBBLjS+MQQSBV&cOe+YWgFqHJW3#miT0]@61$^Eo*Fw[+rIXQNC]h$a3nVQGiiNEek@DkMWLKTi%XlGPUP6r(9sBktc=Pa5r;;APm4%FjCXa^0!~$ujSDDBFD]g&/3pyAtP(Zw:0C+7:ieWnyzs0H2T(@db/4r2iSk2,E5UBz^8uPWNaJ6P([,EG/73*:,?oq.mjP_JpPKXzks_oNmbSIwDNBI==2Yr%=8?o_?*0Cbq+C)pvODJN(;B+;a63Bp~aRT%)8yRI7[QF(gN,+TuR+D(7$5@QMQ1^$P$^~~^od?^hQ%S!HlTi?bQ%/x^CwLGqg,)UhP2!g^w7DT?#8jQofqI#FuvGxiU4ANV3c@9#u0?QuQ)?.QFs7JsJ!DkN6&(mIUbdhw7Oof^UbdLEARm4.?%k1ytt?WAqQ@6gIdNF*RulNBvwffp?^a_DXf^-IJR$^@wbj8-4*Sn^sHh%6g7vh93+I9@FJl)~ie#[7QAMmOX,y)F@@KkL3iY+%*tO*W]Pb4fpoMzc,EdT&6uj0fO$zsB)w9Km5pNQrPq4E%*x;LQlW2i=D4TFo%oJQ^VetyMLc/IUE7sT,G6L3SRR.7T#YY#5Vq&BZtY@g.?i[.nfqK~!)Kf=c5]xZuiitNBjfFIRQ#3,:IHE)WJVa2%ZFRCOqTocm6+v1ot.N4]t#SwjvD4!PelG_DVglEPQZEs&1rBSA,/d3!sXUQH@BHchspBCM@B8U;w8o(dtXlD)n8Gc1?k%(IA[n0]6tV~=E(%PfnK%UzAz?jGbI7gCAp,QX#1NvkD]R.Wg%pFPd5^Aif;CkQAX-sRo@Z/6H(HezBh(]aixJ=#(8XXhh!:5[FB:FAioI77^HWI;Qgh-[c&XBny6]#KNP&3Rr9=QS7Obc#UN$F@ZWjC;,RwZT6i:_6p9+Dipp1nZVO0_;;kKmKu:$eB1:.vR!DiHg(O9R-5Me(1R23ksC=8d8K)g)ixp-hpv]]d!fq0wP&]gA5%ql7n3Y~fsB86J:h!/@8FAJ[h3s^ZURfR5wh!/&DsD*fZYZ1bbD7A#~t-AN?70a$D+22ZIlNf?TD=[-~aTRznE@Mo(qSEd~3&8CQfv;eoAy)^(Vz%T(OTgT[0==e?M;qR[GL!JBLxCFbHe^4)06@xqTC@N*cb(!qQKF!kW,Cfipwbon:yTdxNxBp+=FHE,XMhy51)GHnSADPy[#_Z:F-x&Q2n$e,D+LYLS$Kkxkgg]^0[IrB,*cXkh!/SUF7sHsix,a&zr]xsSl=!xn75qK1=.+hc&-O]3hy:xn5qk50[D_-0I2lwqNG_Rz/d~Q8e~=:6wx#(UJ8jZ5iau#Y6:J($S8$Oyveu15Nuit$csoS5w7c_)rx7O5U%SRUDnL9tednTg^I=qP?ouWu2OLJEOPKb:/v]%r,BNF!qobO^DjV?[n)ixrx7tgU]^ilg;U-_?0i4oX@nCns$w.e/Mv#V(2?IF,2huZ6=bhvMGEEE,hqW$$mx6n*GYsc#@JR!i#~)a#M?L!w2FkQfl4Ssn82%+oPG#V3=b%/CU6UPg1Cu/C1GCBbBDm9z+fO~a@~SW7IT~]l+QdKAzmaJN);W*eRB(1jni3$LmP+_IuI[#QC/rlk~qb9fvIT0)K/yAS/K9U@YV]lrz]_DihwN?3&k*;2p5&rVns&]h!:UAyalF]V([M%AgdPPH*8tZ;7[Y9TD(BK7M.!X?=]ru)b@.k=oPb1qS=)I.FQb;;n0sQtZ[9TQu.h?xTrw!4)j@UP2.KZ%T!]$E1dK^y)MvhDU*yqUlfrJCR2(c-:Ytv7=*2IhlfqXMH#V+PNI/2L.[c^m!*fng,@84@Tr[*X=~Jsqrx=mw6n2GTvF+1p;V!zI9hg~qV6qO3MR!C[bDLmODaOrsIa$zHSAb+74:p0UWZy/]Rm.tXufrV2dGpP6!ZKlK#GtSpx*?l(QiaT5V*D1VG]GS;x3qrF&gu@kLb6WDBT2EDHJ^P6ZFb)mJqK;7KjRgf[-ye5aC/$q6O(?#Z%G.m*TB;q3y9qSX9W!fqGe^-9A%qfqEE-AX7z1m3kQy?f43I/a4UoMW+x8.T8ghMhnozT;7SFOFyEgAgfv70[xn;V71bb3LIA27O@YwUS;j9Ag%l[q!dKNZe$8%)(^f.ab8wI-sxVEZ^Te!/w%=R@.*.cFQR%:F#@+P9I.7QWW%sxu8~9-QCEUuCE#iR-Y~YY1:kjU5n+*n1:kmhK_QLK1:tv!=n-5t[T((Nc(s64?[~g80-^H:NuCfd1Ahw&+s@a$b^78mM!U?]3=Zaz+v*mXbS7QqLc6VBcU($9Qcd[g3=gYWI2absfFfPjGw:Cqg(6uBxx%v(gc,!%^H7CzsNSJZ1XK60=e(as1VFp)U3c4wbCosTEFoR/M7#[dBq/w1JVX@yh9X[EK)en;cp1C?Q9#I%.Sj;/K)eiIcp8./GL#sBOTNnR0/D^Z))7UhwY;Ccn-[/4rh*~sq3^I;Xi@CGg;F6E;:C76tS4a,I9TbhjjSpT3tEyDp#[SbP[=I:iS(&qfobPLkbtHfEIxQzcNV8OM//XjLb1QaV&Q6%v~wu6!SMp/-sw)hkn!R7u3wP:yjWehM9L^bicIemjYT+v,qK:Y(;koPQ:uc8V5u~LV#rki6*878p$i.%5H5ogy9#N9)LI2iF-UPWcA&KGEj=5l+!mw)htG-x-;sdeu906;Rx;PoJt_qdLb:c,3=Sl=yloWBM@U03x[YD[&L!f9F+=w82$wmL5YG[m[,,[pku!xf-ap3i1.q=j0Yp$DaR]lA8DU2HSpdMLPZ:1OSxW$ig;L#sELxKIophZ(/[nI3qHeJo/sU$w#A_^a*FCc:dm1c/M!CtZW@mkRS2+z((ji:bO1Z73G$;!?=$433j38Xr9z+#~YeEbQLf]ZCa;xDJq7_+jE0oS5DW)z2r[Cv.PY^wCB3!2YxlJI#D04VOlNOtlOtXtrDb~S7DKQ8aQ4/mxO_mOOIuI?XBwVH@Qx.dzj&X]HDVxYeVIK%rUJx!=A#)E(g@~OmLqf0SaVb$?H?K$XL.?ShN5YpswbB7lY+J/xyD_^ernUzbfpSn:98;X6fwm~F.UqL%g:oF//vIi_WRxjG3m*0qx[iXzNqPdZ=UPPW2q0R?6$+p&5sHOtud][rVg/3P53yt4RUinZ$SqAcU?5i^1*y[Cp=OEJsRBV!fLfjK845jD6&e~Kj*4Jm(Y!=yQEI%Rns_)GEoTH-Q57[mU#W@PMjY$MS-Pf#Qg6bvSgGw]O+,_p6i)CeRJN146+R:&mWnRFrlmzj-Y~2&[8cTComd!D%$R]tOfQuBt^^,XkPQ&-zdZa3%rBk=TyGRyg^26d/c3m!sXswi98:rh(p)WA3O8UBD4S2Fi&Om&55,24Q&HliXr@;Cqx4$Q&a:.(G^)kl6+S]L=qbflPb6PH7P(9+LC-)U7EO!;MMA:_+oINEq.nE#ELiqfWIicEiqSC;/fzKZMZSWhNU5$7Sx]3%6it:b=qQ-CaqM3_7P%lTdkVh/qyfcWAW4UpsTR241!qrO#b0!YC!&,@sXnn.7+U5;xqvGD3coiN+J$JW$^l03fdQ1MVc=2cD9G$mj1*,IPooOa!pF:oIssEsf&?Y?evwKPQbT~G-41u:762Wh3Wfg/0:v.FYHp&S-Hcg~G/x*+7OZY67mEGSvf],iThrx2BBO9bo?fRrR7wD~Kq-bV6Vep)1vGn#8_rs]11qxu=l)v]jCiJzD/e5+OB7?qCI$*jg0xSC(&0/DSL*1f$SQl@9@.!A1y5?:I:NtOs8(TX4!WBlwO?qEi_aqrBZB$#szNbJfKo#Up-]:)3X?]nC.R^@Yl=/R-H;rN$Ustq7Cm;.4GKrN);o!E+0d:c1c3oS-sd-91CdY^TAN6w2r4v4Rpu6@#XnICs,mDArVi0jtXj2rrm8AGi&=7ORmDwT*W%)#kp!=*i)f/EDoqGh=fAI^Nz96#C5f$tM!JYjgb*A%t0xMLB8jm=.q:N$?Q-%*BKRAl.EXxYEpjMYP[!Qr$SB.ezVH,Ig]k0*HR76er/sy^e0tB^W[IC&7N+1WfqsxiyLewb7P!.X7LQz[8y[$MMMB01++xx4q.qm/R9O0[W!5P~iqSU^[9)8@0VC6,K.eAV*D%Be!B5&?.FKpmEA:EH#_uMMNw$j7La*b6xgkbgR0eRYE,5ecOhOfwg&81.t^GK#sWw4hyi$cwqiiW3Xc!KiHIP7F6#eWf[-S%oPq+vR!lO]d&N0n2rUg*^?m-g$d?A9C6mKjl9_3Y?lLSQ:p-].]@wc3$EPJR@Y!*IlO,Krb!ldSfLXk/nQa:1~ZYd$CLMjxZqSPy&3NjWIUB#=$Ob3FYc(pmfHgH-,7N,-]&x/+r)r:@(k!o^^nn0w&DtwSs8x&1/G(8JeqNc0[)PYgI=p8DRg8A,;JaJM3Q$(P(G%aS,%tJi%vrH+a3sblj3&$vkg$~3HaZDMa[WUhCKr]w)),70Y4Fa4?icp~t+]I^bS!4pFkgT$;0F+UY6qt%CMT$%Yv[z&XaZ#lL@mHpEDm5fj/N3J=Pl.~jBEMOMS0P#_4H8CZNBRf_Le,50aA8t.TCoVC#rU]%1[&MtTAWy?EG/g2NLv)5MHfX1@M)b&q.x[8:]5j^3mPg-3qnN^CWT*WYmy;=-H&Vl]*X^Z6#OnJHVS]Io*M,l(NC[-#2BM=DdE&pCKM)m8?4MZ0,s.,hyg~:q7LR~[%y-bQ_Jl0,YMbq6c!Zl#R:ol3UZC~p)w&)TvPq.^J*6@iZ@%LkcB)rM)g9U*r$krO$._R6ed@GV2U;GpaMlcp,/Z:nxLoFDB7%0=)YZeK5UAA-,B~hh~ZBTP;~6[1_IF,eUKDw1v/h_E25wCvFlM.&]98[C9pXj7E%x(yo(-VlnsSZVMalMuPCN3EA-GI+Z2y.kAR9xqO!e35.x~vQFCyu94bxRnqd~K:lYo0jXMwzg,:z]-9_K*sU#sp3,LV2ih_v]qjb=0Oi;;CP-x3ki(NGpAjPg]QcWV)IH/mOr1(/r6ey4:-eL.+o&aAu6(o2laEo0m$H2v^(Mb2g:FA[rK+CpwmMI[4(Q@6(MM)_(3nGcswa2klv^8$=Pg*G5evnHP%wIpjxX:+f3P/nV6,9o/S^@5E/(W(HEO/Vu6]9jMH-R&D0[tcxBA?BY$I(xfR$REGmMNvI]c07WMNfi;jN,;.qK-8guu@LOkJ:393NjoN3&k-XQ]@UF*rdM!A!Jhw6oWr41q#v:lM_=z=mfH@@^T:rDnayApA_F*6Pya8Vv,1j(ZOq+R*4X[qA5c79]m(#MI,!+dg8LYuhVf!)LJ)~M*b-)5E@IX!3uzHrj7+LaZ#c^@c*BjDgV4vXcZbLqlOA#f__i!)DcrpQa~854k.5$P]tNM#btepB^;mrsUx9UTvYbpP4X&D3NA4eszs][MbJW~$f(mXH3U=B7OWU52n#5jiM9n77tp+4ZHhOQo[yw8FVZ98TMOro*E0pKAx8Bgh*+X,DkU&f8Wi+elwS%KU!*d]8W+&yt~ClS!q*su;14%MQa&KDW,O#&qmL9PMKB@Y+9Hwjr3CR~?j3;/B(?GhifLCBAVm~.Pnbg2khRaj?*~ZU6rsK/JBramvggH00a-]%08p&4DKZpPQ50nee%T7qLX-Xs7hy:TR$MTxX4(4OR#-eoxGFUaOZF5e)09$*]h^.z1!$:;l46XYtr%fRNL18,Tv8~Uicp:u[NbpgS^tLJxT7U-9GF&DARqNT=f5(EO+X5N!lOn7;vYX+R0GJT+$uC?kMR[11x+9d=Ped_rj#K:3,oSS148,Pp+zB5uv0~N-E]PTA52-_6lB&ZRf-YF)rSR5aYW?UKA=,V0RY0XU1+SbDKHRLUKOHnMwAL*qQ7QE;crq:SL,mb.^]?UCrB2nMN_9HbpoU*q/AuCL^Wp^Ac1]y[fyYI6#q?s9EvwGpDYDEJm(7sqMo5eKJh~gQN9qNvU&L+6jR73[rs,7iZ*W)]slWoPrX8)xTlN(O,xhE6exfw-fgwFgvf.D=lW+a]b-A.DA~wUe,!bW8?MZwf_T0WG%,&XQ;qEH;kG&KehU.Ihy)4@dqqFpLTZAaxTAkj0oYT((1X/l.3v,%6egM_n~D/M5PB-f?M,%S6]XZ5(+W_ojOB$~0b~e5L%?ZJD1Z1-UKV7Wdp[.ILWq.FRe;;:!XGqd,e~7h!m.T~kYQ@3SJwct=GUloLBtju1*Js@YQoLUrcH50P+G?(N6cFPP(qI^#6Dommm,vKt,mo@NKt1f%NQ&?ielCk.ONctRs(^6Sf(5C2ba2^IH/hH50^/,K&fqUaEw__7Oq$*jEi^Py:3N~p-:mK4/igtF-UAR4/ZLX5nq@XjgYkSEX,6;4Hl?~T=]O438x]2LoJ9UJr+t62~^$C!XT6+NP!f_#Stuu31X93r693nq*Ib8;G7k#iZh/T[7:#G3ZNho9mPy?(.kDntOR~cQ?^shxTWerFHl,r6)1cy4~ktUn$bn9IaB)rUngnHP]JC*)CGh,JcvA=iQ&bmc+!F*(+NZp=kouLc!08*EjQ#;,4*p@Bl34z%N07_7*7gcVv0D$7XeV7Racm(G%5vjd2JTD1sj.QM8b*fsUhJ^epFldhEAGCEL!czx~M7!ie&K/,G!]J:1E/I8w6fV2)voC[7=:^W;roj?ui(X%Q5#BT!jdA)Dr=la0H%AP$^N&xT3e/#V_Ce7Noo:yo*(etrf*b5kw3kT:PnxC[7.hvX,[L2*Zktf~CTx9zxN9!idg99zw$e0,D^/oB:g]BJUt@7O@(vFye=]O#w%cTgou2a4j:qq2tcI0Kq4YQc6&/lqoczA:)nxx:*N_QXc=aJ_nUZSU(h2MQywb2x5?50MT*l7@GCBOgeE]EITAX8x@kCrniez-,P]Czj0]=T7Vd=LM:=bK@/_BrY$RMLtzyM1z^jkd~w9A#k4;(8)A_]r7[hj)KKNPrh+KbAVcGAD9S2=ik.Hjjs-./%cNq98?j(q&2&Pi8blIo;Fu5Ho5UV6$Ov+vCxjj]YtbU!8E6%8:%)Q%(.B_-;/0fRiOL0&G_ih-iqeE0)rchBhqwh/G^xtYsvSfgEC~E*5Xrk*sS90kpisqa8wfmQkaop0BHXG%ulvLvF/p_Nq@CwXTJwBXJg^qv!54@TPZ4X/(Ok3QKM[yL*9d$-6ZnI2lLvWI(4)haxx7(40GGp.HJp1qVIPMeq&%XtDA2H0iWE0odua-HLY#vIvngl4T655^s45x?VVoAD*dXwxe()6;Q%6:cn=.pU#bZ1QiXz=1r1*hWJXx7^LUSm43Yr%cC_oamQMe+TaG=FbJb+M*7FU2RE6Z9ZhusB6*-4SbTJY$;wbIalL-*L0rGE!uBk**j-Ldp,ntu30@E3?ZEX/4,.[mz2j$R8o0=W*pD/_*MQ-?7@!JFHBSGUlMQYdjaBTyAFmLienqa(~X5-(Mu,]]ENEi#x%0u+T(K%EL*W!IbqK:LWKU5e7hTdas/:8_4p4igCbB9br#1,rx7lfts=ujBzqOjoVwgT7dZd?d)-vzeh6oKtatgjy=ZiyW&JlSM(IYhnVi6m-UjXi4G-kf:$h58PBO7L/MTJ@-/8w*7?ys0buo).DI0M2LIk5O:p*Uy7u65O:pVvC9sRn4,n15o(rV-xMjMDmidebQYx^Nc+mh=uk=XtNRE$qQ:aupg~pyRBXtzRw-(WLEp_L(k&kJR.9NH1E._KI+qam/Z/^+@yP+pixMRfPX&n%)]x=fY]U]OZ2sc8Sf)w/BrI3,%tlBl!~]d%JU3J+D/,XPGZbb*n9B-%?]z^:PKJnkLZvf:9s1N2BBo))(lJt$Sn5!zzgr3=Qs&r$zg-QNQE%vrTq@EgLn5xG3=ty59cC3Ag]SQcyZP0$g@ZjVnBv2vgfb,Grh/]Q1ReI%WYVD9s2WjKlu[6h7^bdK072i4?13Pzi(bVREk![-MQ1]pAhU6C(a2Td7P_,WR^:!h&H072p.dL&#L%(4EXn*?.P:iPIFyPW!mZ+k6+u@@q7M9MJ=(ESBC+EH=v&B%MNax*T.eG/qMBPp8nIU:f*B8UBcWewH;JU~&VeU.A[bX#+d)jRHKLHI,ti2FR=z],y-/nHQj)NTBrJkhO^le^g;^MKl!Az-t..qh&]K2pQ6wwG3PPL~Q,z?BU4O#XsI[QV4mePu6_N?hrA]j-5bsnAF.6Ja=dtV^k1(+wD+c6P/oWFRDfJ5:LWd58J:tf^?01Wz[]70rQ)Pgq5G[78O#2p/1+-C8;BcE9W9PX.,GUhpr_1%SKvo1mK&*JJNm_)znjoPV8]6br4)In*L0%uiU^6I@D]UxOG!=G,BJT$h,VT;1E0)kp,VBH)(I.DMp6@q(-YPpm%~,EoDT/6BIh7vhtK?FuA!x]BJwU)mLXacKLJsSC8)0XuRRTb!y4.H6Q*p;P:pbR+ib50)bT/&MqO$/XbTL^ptt&wXkX6ZWH&7@g3LgR#5QUh?2qYb^y2YHySZ9LHu(9X;2XV9_P@M&bJRn+Wj)+7omKa0ao_KV3+/vd496V$_hseLVEl[Y9I2ASyAns.zxfN.6GIR:%V!y:j/dnaYQ,&a.rYqMpMchrA?eThMna:q7D..wHMciy6xSXPlHaU2U5=9ECGb]k9yYVM+VhIvqm4Q.ec~0PFkdX9ypFD%NEQgj,Bov.umHEmd!qk@/9k_8~ZPm$zytfE=+e:!aAT(BOzfl)$VJ@KoFpzY+wU9RLHN7~S5:XdxQ*(H)@AKm(9Xl0,yddpoLE6r;JSrB9P:L3o2nLQ%-]~d9Sn%Se)=ciY2)k7t6$MW3Q#Zn-)nbhyh=:ShcB2.;mc2I,IFKNaX^vjlGhL*gBOq!:CDp8f=c-k.J9w[UT-BFuDtL#pD$xX2mlp8mAnyxHf^pN)-(.?mTg6zlGA&@fw0Rc0&LEHm+dC9iOF*]=6W^ke2S5]w5bgr2y9#*l0;X$.!k%A5vH[+~/h#sIPavWt(5GiH@smoR6mN1VnGS$@38]z[qJ+)[#M]TGR:6en=tQ4MFhKw-=x&;QiWqAY=&yU]Pr.?CxTplN^2$K)aDi*t*CbKX6#rl-*=_K-o;rz(QBNJBnUJAHDCzW2JskWZx0VnKD@(#Ky6zBoa3b(lGL95J@#p5%@e2%?dpLOtLEq:tDLnCLfosrd$W$I6w1@RC3r%1a#04Ql(6U0%!2wAzwScs&aSwbsB6Z^Flo4OpTEobs1_#6(LEfw_v;+z;Dc,JDLXjVNLLTsS9p2I%:JayGyqODDxyEBfSjvbyqKx*%J/oE=snPyKA;_s;v~HA/%97C_+1kV%GE6&#4itzbeZAv@AnoKkw,#o-AnoS5#uaf+N&yO,7ZG-zPHl:m0uc7^rJ9PJLDL0/P)[VEWDxe@M^@J;Vy5:+tpP#jw7_q^k8vk%Vou#=zX8aFvD5JZ]8S#u(GDvKchp(FAe6&8-1vS8yta#7C?r!Ah&3;^@QMyqS6N#TdCDN^f=j*T2Wp[yAg?]^TRd33j[KP#=]mE/=Q1Y+z5G!+po6s,20&H+6gOxpKnija8keW1J*?eQHSmZ#qJ%32s,bIUbXE^kSU=RwD2ys#-6vH$R~jld7(v-tWn3!hlt.aFFZe6lq(ZXoq+Tju96++_V&*8JcD*7LInW;kPMy?i;1UvPT*tA~=,Tp$L8)AK@$?[xLDLnt$E.]k&O[)o%u*t=L4irpNy&hv=zaq3P]UG~Kj;stLa9o7uv+v~RHZnBsw#A(5z!rn5GqlaSe7UjAXK9-s_xYu9#e]e]h+/D1t[oqh$SeDip7i8:,3l2%:uL@sX_MhD)YEN]uKylB3MS9u#UUxJz_Upg&,823QnEmigt4l=.psC2,YFClSgU?T9YOM*2-Cd84C.U0;:(JiI,WlJ!XcafD,kS2;UR4b0GJKF-x(C2o)nv?-:2nXevdRL-OwEoi,XO8xRUaCqRn,BC_RSq)FygX=rpgxFQa!VF@@jU1C0~IvrBYm]JgRgfLgucd1a+RqZaM?dagcK(CD5U=dKsRIU]bOa&p2[v;?w5p;=YDheD.rT9gs:E)IE6*.HvSJs?gASf#?%oS[b1s:0OM;jqjtJ(sOirh#L6==@i2zp7=f(2/KS1kgRK%+UqaF^&F6p-KVE#4pmgcO:]IUx%6lo0e^HR#7WlpuKEhPxDl1*J#^W&+kgMLiJPTY^R!YE/.TM#Bz.QL=4TFts4jIJ]b*Zmwi4IebIVY]OzIJlsRj6(L;NiHlU:rr?b[LokbH6%ce2DChS_hZfLoAMwse#W?L2kB5f~/Y$XP96%Z%;htA*P(F&7BBlPt&Jj][f:DU+z.OKgN&H2qSc9G2rj%M;Fn[cIW+4.=fnya?hy=o81%*XE)hNQGZ?Rtx&@d$Z9E2R?%]k4j/QITt:[:Stb^6BlScjY#(R5UbZb4UCQ7l3pT/lR)Ob~%l)_J/HhiJrn*2VOKr(Fab/7g1HIKfs:@JD&;K&Y5?%q*fvL(I&FuXs;=ly/$paq;g&Di)kUB?H&!B=z!qMI^tZWTMD8-n*/sXFyRP2_FYqAx(Wk4rX.F0tG~4T*_9p0:*KKqB+-,VD~[+RZSjc@#oy*+*1@nnA@$;v-tU*X:lJhf?KAIA5muVTEmE:Ks!(*#Z(~FXeuC@KCn!xP*goVQ26@o-~rf=xpfsolcAXkL,[RZR3YV,LCWoMh.fVi2vFf*X2d9bPRqU)iwK1c(~O0!00akHR24Y=N~j?@3Sklz0Y$2lYL@CQ5UIeSMc[C(N.);!QM2L&tY#B2h&f#ga,)ApiuYL%=^$J?4wTdo0Eh(%$EHP0ro].D3WSDSXAtt5r$dV/Le^:F+tEfXF;^TBl[#sRRD%Gh=GAAp@q7#hi.xAKqNk^xL?F:kKH]#*S_J(WQd^)7Oa%sx.fH[#(o[HY#ZZM$l,i%W8iOYM$mw!Q8Hb!hP+0Ghb]Y@YP(Uaw)D%5vz/r@P2O&DOkg46@V8~RS7:^&ebM#tjG)s=#YLa3#[00Vs1v5Z:X6R@*XmR3dDR?JU7/cWk4fIs#@^Z%n2ONM-:4zA$9AJQ,y[W75AyVYH[4zVO5aQN;Jvf7l0R"⟩]⟩

end DiskCovering.N30.Lower.B17.Base16.B16.ElevenFinalData
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {rev : Bool} {z : Site→Point}

structure CapBill (w : ℕ) (t : Tri) (f : (original M).val.Face) : Prop where
  rods : ∀ i∈corners t,sqDist (z (node w)) (z (node i))≤(optimalRadius M.count)^2
  positive : 0≤DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger.turn z t
  area : 4*DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger.turn z t=8*B15.PositiveCells.OriginalRows.originalArea M f

structure RootBill (r : RootFace) (f : (original M).val.Face) : Prop where
  rods : ∀ i∈corners r.tri,sqDist (z (node r.w)) (z (node i))=(optimalRadius M.count)^2
  mirrored : sqDist (z (node r.opposite)) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger.mirrorPoint z r)≤(optimalRadius M.count)^2
  positive : ∀ v∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.support r,0≤DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger.turn z v
  area : 4*DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger.turn z r.tri=8*B15.PositiveCells.OriginalRows.originalArea M f

theorem cap_bill {f : (original M).val.Face} {a b c : Fin (original M).val.m}
    (F : Mark (original M).val rev f a b c) {i j k w : ℕ}
    (A : z (node i)=placed M rev a) (B : z (node j)=placed M rev b) (C : z (node k)=placed M rev c)
    (W : z (node w)=witness M rev f) : CapBill M (z:=z) w (i,j,k) f := by
  have labels:=named M F
  have turn : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger.turn z (i,j,k)=orient (placed M rev a) (placed M rev b) (placed M rev c):=by
    change orient (z _) (z _) (z _)=_;rw [A,B,C]
  refine ⟨?_,turn.symm ▸ (positive M F).le,?_⟩
  · intro t ht
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · rw [W,A];exact cap_leg M rev f (by rw [labels];simp)
    · rw [W,B];exact cap_leg M rev f (by rw [labels];simp)
    · rw [W,C];exact cap_leg M rev f F.third
  · rw [turn]
    linarith only [source_area M F]

theorem mark_directions {f : (original M).val.Face} {a b c : Fin (original M).val.m}
    (F : Mark (original M).val rev f a b c) :
    (if rev then (c,b) else (b,c))∈directedEdges (positiveTriangle f) ∧
      (if rev then (a,c) else (c,a))∈directedEdges (positiveTriangle f) := by
  have hit : c∈(positiveTriangle f).vertices:=positiveTriangle_vertices f ▸ F.third
  cases rev
  · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid (original M).val.normalizedCover f)
      F.side hit F.ca F.cb
  · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid (original M).val.normalizedCover f)
      F.side hit F.cb F.ca).symm

theorem root_bill {a b d : Fin (original M).val.m} (R : Root M rev a b d) {i j k w t : ℕ}
    (A : z (node i)=placed M rev a) (B : z (node j)=placed M rev b) (C : z (node k)=placed M rev R.extra)
    (W : z (node w)=witness M rev R.face) (T : z (node t)=placed M rev d) :
    RootBill M (z:=z) ⟨w,(i,j,k),t⟩ R.face := by
  have labels:=named M R.mark
  have ⟨bc,ca⟩:=mark_directions M R.mark
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · rw [W,A];exact R.exactLeg ⟨a,by rw [labels];simp⟩
    · rw [W,B];exact R.exactLeg ⟨b,by rw [labels];simp⟩
    · rw [W,C];exact R.exactLeg ⟨R.extra,R.mark.third⟩
  · change sqDist (z (node t)) ((z (node i)).1+(z (node j)).1-(z (node w)).1,
      (z (node i)).2+(z (node j)).2-(z (node w)).2)≤_
    rw [A,B,W,T];exact R.mirrored
  · intro v hx
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.support,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change 0≤orient (z (node i)) (z (node j)) (z (node w));rw [A,B,W];exact R.inside _ _ R.mark.side
    · change 0≤orient (z (node j)) (z (node k)) (z (node w));rw [B,C,W];exact R.inside _ _ bc
    · change 0≤orient (z (node k)) (z (node i)) (z (node w));rw [C,A,W];exact R.inside _ _ ca
  · change 4*orient (z (node i)) (z (node j)) (z (node k))=_
    rw [A,B,C]
    linarith only [source_area M R.mark]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced minimum_price)
open DiskCovering.N30.Lower.B16.LongCells.Eight (left right)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (dot sqNorm vsmul)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w) (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight)

include eight in
theorem chord_bound (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (three : C.inside=3) :
    sqDist (originalPin M C.first) (originalPin M (afterPin M C.first 5))≤93/50:=by
  let θ:=sweep M C.first 5
  let j:=afterPin M C.first 5
  let p:=originalPin M C.first
  let q:=originalPin M j
  have pay:=minimum_price M hb S C
  have short : θ<3/4:=by simpa [Priced,eight,three,θ] using pay
  have n : (original M).val.B=16:=M.trace_initial.symm ▸ hb
  have start : 0<θ:=DiskCovering.N30.Lower.B16.LongCells.LimitPins.sweep_pos M C.first 5 (by omega) (by omega)
  have trig : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (3/4) 0 (6818/10000)=true:=by native_decide
  have cap:=(DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ trig).2
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at cap
  have rising:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤θ by linarith only [start,Real.pi_pos])
    (show (3:ℝ)/4≤Real.pi/2 by linarith only [Real.pi_gt_d2]) short.le
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi start.le (by linarith only [short,Real.pi_gt_d2])
  have sq:=pow_le_pow_left₀ sn (rising.trans cap) 2
  have a:=(sweep_frame_any M C.first 5).1
  change dot (vsmul (Q M) p) (vsmul (Q M) q)=(Q M)^2*Real.cos (2*θ) at a
  have prod : dot (vsmul (Q M) p) (vsmul (Q M) q)=(Q M)^2*dot p q:=by dsimp [dot,vsmul];ring
  rw [prod] at a
  have dot_eq:=mul_left_cancel₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1)).ne' a
  have d : sqDist p q=sqNorm p+sqNorm q-2*dot p q:=by dsimp [sqDist,sqNorm,dot];ring
  rw [show sqNorm p=1 from pin_unit M _,show sqNorm q=1 from pin_unit M _,dot_eq,Real.cos_two_mul] at d
  change sqDist p q≤93/50
  nlinarith only [d,sq,Real.cos_sq_add_sin_sq θ]

theorem ends_paid (count : (original M).val.B=16) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (wsize : ℕ) (size : C.inside=wsize) (bound : wsize≤4) :
    let v:=z M C eight K count
    let r:=optimalRadius M.count
    Fits v r (wall 16) ∧ Fits v r (wall (17+wsize)) ∧ Fits v r (turn (0,16,34)) ∧ Fits v r (turn (36,17+wsize,wsize+2)):=by
  let v:=z M C eight K count
  let r:=optimalRadius M.count
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.size M C eight
  let ix (j : Fin 9):=j.cast (congrArg (·+1) n)
  have unit : sqNorm (v (pin 0))=1:=by rw [show v (pin 0)=_ from pin_position M C eight K count 0,pin_unit]
  have power (j : Fin 9) (s : (j.val:ℕ)*(2*C.pairs-j.val)=7) : Fits v r (wall (orderSites wsize j)):=by
    have h:=world_power M hb S C (ix j)
    change sqNorm (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight j))+
      (j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ)*r^2≤1 at h
    have rate : (j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ)=7:=by exact_mod_cast s
    rw [rate] at h
    dsimp only [Fits,wall,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost]
    rw [ite_eq_right Bool.false_ne_true]
    change Energy.Graph.IntegerGram.value (diag (node (orderSites wsize j)) ++ neg (diag (pin 0))) (Energy.Graph.Physical.coords v) ≤ _
    rw [value_append,neg,value_scale]
    have hd1 : Energy.Graph.IntegerGram.value (diag (node (orderSites wsize j))) (Energy.Graph.Physical.coords v) =
        8 * sqNorm (v (node (orderSites wsize j))) := diagonal v _
    have hd2 : Energy.Graph.IntegerGram.value (diag (pin 0)) (Energy.Graph.Physical.coords v) =
        8 * sqNorm (v (pin 0)) := diagonal v _
    rw [hd1,hd2,unit]
    dsimp only [v]
    rw [walked M C eight K count wsize size bound]
    norm_num
    linarith only [h]
  have bend (a b c : Fin 9) (ab : a.val+1=b.val) (bc : b.val+1=c.val) :
      Fits v r (turn (orderSites wsize a,orderSites wsize b,orderSites wsize c)):=by
    have h:=consecutive M C (a:=ix a) (b:=ix b) (c:=ix c) ab bc
    dsimp only [Fits,turn,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost]
    rw [ite_eq_right Bool.false_ne_true]
    rw [triangle_value]
    dsimp only [v]
    rw [walked M C eight K count wsize size bound,walked M C eight K count wsize size bound,walked M C eight K count wsize size bound]
    norm_num
    change orient (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight a)) (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight b))
      (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight c))≤0 at h
    linarith only [h]
  exact ⟨power 1 (by change 1*(2*C.pairs-1)=7;omega),power 7 (by change 7*(2*C.pairs-7)=7;omega),
    bend 0 1 2 rfl rfl,bend 6 7 8 rfl rfl⟩

include eight K in
theorem local_paid (count : (original M).val.B=16) (hn : M.diagram.m=30) (hb : M.diagram.B=16)
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (three : C.inside=3) (T : Sides M C eight K)
    (two : 2≤(Classification.ThreeEdge.insideSites (original M).val (rawCut M C eight K)).card) :
    ∀ a∈localBills,Fits (z M C eight K count) (optimalRadius M.count) a:=by
  let v:=z M C eight K count
  let r:=optimalRadius M.count
  obtain ⟨left,right,clock0,clock1⟩:=ends_paid M C eight K count hb S 3 three (by decide)
  have chordPaid : Fits v r chord:=by
    have h:=chord_bound M C eight hb S three
    dsimp only [Fits,chord,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost]
    rw [ite_eq_right Bool.false_ne_true]
    rw [distVec,distance,show v (node 0)=_ from pin_position M C eight K count 0,
      show v (node 5)=_ from pin_position M C eight K count 5]
    norm_num
    change sqDist (originalPin M (afterPin M C.first 0)) (originalPin M (afterPin M C.first 5))≤93/50 at h
    linarith only [h]
  intro a member
  rcases List.mem_append.mp member with legs|tail
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp legs
    exact root_rods M C eight K count 3 three (by decide) u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
  rcases tail with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bill M C eight K count 3 three (Or.inl rfl) hn T two
  · exact left
  · exact right
  · exact clock0
  · exact clock1
  · exact chordPaid

theorem one (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (three : C.inside=3) :
    (Classification.ThreeEdge.insideSites (original M).val (rawCut M C eight K)).card=1:=by
  obtain ⟨sides⟩:=original_sides M C eight K hb S
  have positive:=Finset.card_pos.mpr ⟨_,sides.interior⟩
  by_contra ne
  have two : 2≤(Classification.ThreeEdge.insideSites (original M).val (rawCut M C eight K)).card:=by omega
  have n : (original M).val.B=16:=M.trace_initial.symm ▸ hb
  let a:=C.first.cast n
  let y:=spill M C eight K
  let v:=z M C eight K n
  let r:=optimalRadius M.count
  have ringBills:=boundary_bills v r (fun i=>by simpa only [v,z,on_pin] using (original_ring M n a false i).1)
    (fun i=>by simpa only [v,z,on_pin,on_owner] using
      And.intro (original_ring M n a false i).2.1 (original_ring M n a false i).2.2.1)
  obtain ⟨row,yes⟩:=Block000.checked
  apply rejected v r (by dsimp [r];linarith only [M.above_fifth]) (radius_bound M).le row yes _ (chart_floor M n a false y)
  intro b mem
  rcases List.mem_append.mp mem with standard|extra
  · rcases List.mem_append.mp standard with circles|rods
    · exact ringBills b (List.mem_append_right _ circles)
    · exact ringBills b (List.mem_append_left _ rods)
  · exact local_paid M C eight K n hn hb S three sides two b extra

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (cost)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B15.PositiveCells.ShellFan Classification.MinimumStress Classification.MinimumWeights
open scoped BigOperators
noncomputable section

def advance {K : ℕ} (s i : Fin K) (m j : ℕ) : ℕ:=
  if i=s then (if j=0 then m else 3-m) else 1
def offset {K : ℕ} (s i : Fin K) (m j : ℕ) : ℕ:=∑k∈Finset.range j,advance s i m k

structure Ring {n : ℕ} (D : RadialStrictVoronoiCover n radius) (a : Fin D.B) (x : Fin D.m) (m : ℕ) where
  K : ℕ
  size : 10≤K ∧ K≤12
  shell : Fin K ↪ Fin D.m
  mark : Fin K
  at_mark : shell mark=x
  interior : ∀s,shell s∈D.interiorSites
  count : Fin K→ℕ
  width : ∀s,count s≤3
  value : count mark=2
  mass : (∑s,count s)=15
  base : Fin K→Fin D.B
  start : base mark=a
  next : ∀s,base (finRotate K s)=path D (base s) (offset mark s m (count s))
  soo : ∀s (j : ℕ),j<count s →
    let l:=path D (base s) (offset mark s m j)
    let r:=path D (base s) (offset mark s m (j+1))
    ∃f : D.Face,f.val={shell s,O D l,O D r} ∧ (O D l,O D r)∈directedEdges (positiveTriangle f)
  sso : ∀s, let o:=O D (base (finRotate K s))
    ∃f : D.Face,f.val={shell s,shell (finRotate K s),o} ∧
      (shell (finRotate K s),shell s)∈directedEdges (positiveTriangle f)

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

theorem record {a : Fin M.diagram.B} {x : Fin M.diagram.m} {m : ℕ} (_side : m=1 ∨ m=2)
    (R : Marked M P T.full a x m) (hn : M.diagram.m=30) (hb : M.diagram.B=16) : Nonempty (Ring M.diagram a x m):=by
  let D:=M.diagram
  let full:=T.full
  obtain ⟨s,sx,sm,base,span,mk⟩:=R.centered
  have bound:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn.le T.ears_le_one
  have jm (i : Fin P.size) (j : Fin (width M P full i)) : jump M P full i j=advance s i m j.val:=by
    by_cases equal : i=s
    · subst i;simpa only [advance,ite_true] using mk j
    · have ne : x≠P.vertex i:=by rw [←sx];exact P.vertex.injective.ne (Ne.symm equal)
      simpa only [advance,ite_eq_right equal] using R.others i ne j
  have eq (i : Fin P.size) {j : ℕ} (inStar : j≤width M P full i) :
      DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.offset M P full i j=offset s i m j:=by
    apply Finset.sum_congr rfl
    intro k hk
    have small : k<width M P full i:=(Finset.mem_range.mp hk).trans_le inStar
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.cost,dite_eq_left small] using jm i ⟨k,small⟩
  have widthBound (i : Fin P.size) : width M P full i≤3:=by
    have h : ∀j : Fin (width M P full i),1≤jump M P full i j:=by intro j;unfold jump;split <;> decide
    have price:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>h j)
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sum_steps] at price
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at price
    exact price.trans (bound.cap i)
  have last (i : Fin P.size) : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P (finRotate P.size i)=index M P i:=by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first
    exact congrArg (index M P) ((finRotate P.size).symm_apply_apply i)
  have all (i : Fin P.size) (k : ℕ) (h : k≤width M P full i) :
      site M P full i ⟨k,by have :=length_three M P full i;unfold width at h;omega⟩=
        path D (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P i) (offset s i m k):=by
    rw [←eq i h];exact DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P full T.ears_le_one i k h
  refine ⟨⟨P.size,T.sizes,P.vertex,s,sx,
    fun i=>by change P.vertex i∈interiorSites M.diagram.center;rw [←full];exact (Finset.mem_inter.mp (P.vertex_mem i)).1,
    width M P full,widthBound,sm,R.total,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P,base,?_ ,?_ ,?_⟩⟩
  · intro i
    rw [last]
    exact (last_serial M P full i).symm.trans (all i _ le_rfl)
  · intro i k hk
    let j : Fin (width M P full i):=⟨k,hk⟩
    obtain ⟨lab,_,turn⟩:=atom_incidence M P full i j
    have left' : left M P full i j=path D (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P i) (offset s i m k):=all i k hk.le
    have right' : right M P full i j=path D (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P i) (offset s i m (k+1)):=all i _ (by omega)
    exact ⟨atom M P full i j,by rwa [left',right'] at lab,by rwa [left',right'] at turn⟩
  · intro i
    refine ⟨P.outsideFace i,?_,P.outside_edge i⟩
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first,show DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P (finRotate P.size i)=i from (finRotate P.size).symm_apply_apply i]
    change _=({P.vertex i,P.vertex (finRotate P.size i),M.diagram.boundary.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex M.diagram.boundary P i)} : Finset (Fin M.diagram.m))
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq,P.outside_vertices]

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B} (B : Bridge D i (path D i 3))

theorem mixed_marks {r : Fin 3} (hb : D.B=16) (F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D B r) (ear : r≠0) :
    let m:=if r=1 then 2 else 1
    ∃ f g : D.Face,B.middle∈f.val ∧ B.middle∈g.val ∧
      (O D i,O D (path D i m))∈directedEdges (positiveTriangle f) ∧
      (O D (path D i m),O D (path D i 3))∈directedEdges (positiveTriangle g):=by
  have row : ∀ k : Fin 3,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.leftTag k∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.chart k ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.rightTag k∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.chart k:=by decide +kernel
  obtain ⟨f,_,A⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.ordered D B hb F _ (row r).1
  obtain ⟨g,_,Z⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.ordered D B hb F _ (row r).2
  have has (t : Fin 7) (u : D.Face) (order : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Order D B t u) (h : (4:Fin 5)∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.vertices t) :
      B.middle∈u.val:=order.labels.symm ▸ (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.in_tag D B hb 4 t).mpr h
  fin_cases r
  · exact (ear rfl).elim
  · exact ⟨f,g,has _ _ A (by decide),has _ _ Z (by decide),A.ab,Z.ab⟩
  · exact ⟨f,g,has _ _ A (by decide),has _ _ Z (by decide),A.ab,Z.ab⟩

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    let D:=(original M).val
    ∀ (i : Fin D.B) (B : Bridge D i (path D i 3)) (r : Fin 3),
      DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D B r → r≠0 → Nonempty (Ring D i B.middle (if r=1 then 2 else 1)):=by
  rw [show (original M).val=M.diagram from M.trace_initial]
  dsimp only
  obtain ⟨P,T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hm hb
  intro i B r F ear
  obtain ⟨f,g,fc,gc,fe,ge⟩:=mixed_marks M.diagram B hb F ear
  have pick : (if r=1 then 2 else 1)=1 ∨ (if r=1 then 2 else 1)=2:=by split <;> simp
  exact record M P T pick (from_two M P T.full hm hb T.ears_le_one B.inside pick fc gc fe ge) hm hb

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.OwnerWindows Classification.PinRodWindow
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
open B18.CappedArc (Row)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped Fin.NatCast

def left {k:ℕ} (b:Pin) (w:List ℕ) (i:Fin k):Pin := b-1+(DiskCovering.N30.Lower.B16.Individual.prefixSum w i.val:Pin)
def right {k:ℕ} (b:Pin) (w:List ℕ) (j:Fin k):Pin := left b w j+1+(w.getD j.val 0:Pin)
def insert {k:ℕ} (b:Pin) (w:List ℕ) (q:Matrix) (ij:Fin k×Fin k) : Matrix :=
  let a:=left b w ij.1
  let z:=right b w ij.2
  let top:ℤ:=337280000-(if z<a then 1000000000 else 0)
  if steps a z≤9 then matrixOfFn (fun i j:Pin=>if i=a ∧ j=z then min (bound q i j) top else bound q i j) else q

def close {k:ℕ} [NeZero k] (b:Pin) (w:List ℕ) (edges:List (Fin k×Fin k)) :=
  closeFrom 16 matrixTop (edges.foldl (insert b w) (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=k) b w))

@[no_expose] def consistent {k:ℕ} [NeZero k] (b:Pin) (w:List ℕ) (edges:List (Fin k×Fin k)) :=
  let q:=close b w edges
  (List.finRange 16).all fun i=>decide (0≤bound q i i)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16)
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full

def Mounted (edges:List (Fin P.size×Fin P.size)) : Prop :=
  ∀ij∈edges,∃f:M.diagram.Face,P.vertex ij.1∈f.val ∧ P.vertex ij.2∈f.val

theorem first (i:Fin P.size):left ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W i=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start M P hb i :=
  (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.first M P T hb i).symm

theorem last (j:Fin P.size):right ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W j=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M P hb j := by
  rw [right,first M P T hb,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.digit M P T j,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M P T hb j]
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start
  abel

theorem chordBound (ij:Fin P.size×Fin P.size) (f:M.diagram.Face) (one:P.vertex ij.1∈f.val) (two:P.vertex ij.2∈f.val)
    (short:steps (left ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.1) (right ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.2)≤9) :
    delta D (left ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.1) (right ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.2)≤337280000/1000000000 := by
  let a:=left ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.1
  let z:=right ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.2
  have path:Joins D hb .eight a z:=by
    rw [show a=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start M P hb ij.1 from first M P T hb _,
      show z=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M P hb ij.2 from last M P T hb _]
    exact DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.joins_chord M P hb _ _ f one two
  have n:(steps a z:ℝ)≤9:=by exact_mod_cast short
  have upper:=actual_window_upper D hb a z
  by_cases low:0≤delta D a z
  · have high:delta D a z<1-(LengthBand.eight.cap:ℝ):=by
      norm_num [Classification.OwnerWindows.LengthBand.cap,maxTurn] at upper ⊢
      linarith only [upper,n]
    have h:=cap D hb .eight a z path low high
    norm_num [Classification.OwnerWindows.LengthBand.cap] at h
    change delta D a z≤337280000/1000000000
    linarith only [h]
  · change delta D a z≤337280000/1000000000
    linarith only [lt_of_not_ge low]

theorem physical [NeZero P.size] (hm:M.diagram.m≤30) (zero:ears D=0) (edges:List (Fin P.size×Fin P.size))
    (mount:Mounted M P edges) : consistent ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W edges=true := by
  obtain ⟨F,profile⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.physical M P T hb hm zero
  have prior:=initial_valid F (fun i j=>by
    rw [profile,profile]
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.matrix_bounds M P T hb hm i j
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.scaled,mul_sub,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.origin] using h)
  have next (ij:Fin P.size×Fin P.size) (actual:∃f:M.diagram.Face,P.vertex ij.1∈f.val ∧ P.vertex ij.2∈f.val)
      (q:Matrix) (valid:Valid F q):Valid F (insert ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W q ij):=by
    obtain ⟨f,one,two⟩:=actual
    unfold insert
    dsimp only
    split
    · rename_i short
      have h:=chordBound M P T hb ij f one two short
      intro i j
      simp only [bound,matrixOfFn_get]
      split
      · rename_i hit
        obtain ⟨rfl,rfl⟩:=hit
        push_cast
        refine le_min (valid _ _) ?_
        rw [profile,profile]
        by_cases seam:right ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.2<left ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W ij.1 <;>
          norm_num [delta,seam] at h ⊢ <;> linarith only [h]
      · exact valid i j
    · exact valid
  have loop (es:List (Fin P.size×Fin P.size)) (valid:Mounted M P es) (q:Matrix) (start:Valid F q) :
      Valid F (es.foldl (insert ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W) q):=by
    induction es generalizing q with
    | nil => exact start
    | cons e es ih =>
      exact ih (fun t h=>valid t (List.mem_cons_of_mem _ h)) _
        (next e (valid e List.mem_cons_self) q start)
  have initialF:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.extended F (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.all_from F prior)
  have paid:=valid_close F (loop edges mount _ initialF)
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have h:=paid i i
  rw [sub_self,mul_zero] at h
  exact_mod_cast h

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SingleCap
open DiskCovering.N30.Lower.B16.SingleCap (Price conditions schur)
open DiskCovering.Geometry.Basic (length sqNorm)

open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Energy.Schur.SharedSchurKernel
noncomputable section

def rows := DiskCovering.N30.Lower.B16.SingleCap.Shell10.rows ++ DiskCovering.N30.Lower.B16.SingleCap.Shell11.rows ++ DiskCovering.N30.Lower.B16.SingleCap.Shell12.rows

theorem accepted {p : Price} (member : p ∈ rows) : DiskCovering.N30.Lower.B16.SingleCap.check p=true := by
  have all : rows.all DiskCovering.N30.Lower.B16.SingleCap.check=true := by
    simp only [rows,List.all_append,DiskCovering.N30.Lower.B16.SingleCap.Shell10.checked.2,DiskCovering.N30.Lower.B16.SingleCap.Shell11.checked.2,DiskCovering.N30.Lower.B16.SingleCap.Shell12.checked.2,Bool.and_true]
  exact List.all_eq_true.mp all p member

theorem size : rows.length = 1121 := by
  rw [rows,List.length_append,List.length_append,DiskCovering.N30.Lower.B16.SingleCap.Shell10.checked.1,DiskCovering.N30.Lower.B16.SingleCap.Shell11.checked.1,DiskCovering.N30.Lower.B16.SingleCap.Shell12.checked.1]

def Price.slot (p : Price) (back : Bool) (i : ℕ) := if back then p.ring.k-1-i else i

private theorem bounded (p : Price) (ok : DiskCovering.N30.Lower.B16.SingleCap.check p=true) (z : Site→Point) (x : Point) (s : ℝ)
    (hs : s^2≤(radiusCap:ℝ)^2) (rods : Contacts z s p.ring.k p.ring.code)
    (ownerArea : cycleFlux 16 owner z≤2*s^2*42*(triangleCap:ℝ))
    (core : cycleFlux p.ring.k (shell p.ring.k) z ≤
      2*s^2*((26-(p.ring.k:ℝ))*(triangleCap:ℝ)-(p.ring.debit:ℝ)/1000))
    (unit : ∀ i : Fin 16, sqNorm (z (site i.val))=1)
    (floor : (jointFloor:ℝ)≤jointEnergy z)
    (legs : sqDist x (z (shell p.ring.k p.a))≤s^2 ∧ sqDist x (z (shell p.ring.k p.b))≤s^2 ∧
      sqDist x (z (shell p.ring.k p.c))≤s^2) : False := by
  have h := conditions ok
  have main := shape_bound_of_bill p.ring z s hs
    (rod_bill_of_prices p.ring h.lengths h.prices z rods) ownerArea core
  have pins := unit_anchor_of_length p.ring h.pins z unit
  have margin : (radiusCap:ℝ)^2*(max 0 (p.ring.budget:ℝ)+p.u+p.v+p.w)+(p.ring.diagBudget:ℝ) <
      (den:ℝ)*(jointFloor:ℝ) := by
    have strict := h.margin
    unfold DiskCovering.N30.Lower.B16.SingleCap.Price.budget at strict
    exact_mod_cast strict
  have pos := schur p z x ok
  have a := mul_le_mul_of_nonneg_left (legs.1.trans hs) (by positivity : (0:ℝ)≤8*p.u)
  have b := mul_le_mul_of_nonneg_left (legs.2.1.trans hs) (by positivity : (0:ℝ)≤8*p.v)
  have c := mul_le_mul_of_nonneg_left (legs.2.2.trans hs) (by positivity : (0:ℝ)≤8*p.w)
  rw [pins] at pos
  unfold DiskCovering.N30.Lower.B16.SingleCap.Price.cost at pos
  norm_num only [den,Int.cast_ofNat] at pos margin
  linarith only [pos,main,a,b,c,floor,margin]

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r₀" => optimalRadius M.count

/-- A chart in either direction of the true shell circle uses the witness
of its named original SSS face. The same embedding pays its three rods and
all the oriented terms of the sixteen-switch network. -/
theorem physical (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (empty : originalRuns M w=∅) (p : Price) (member : p∈rows)
    (size : p.ring.k=P.size) (back : Bool)
    (word : digits p.ring.k p.ring.code = if back then (sourceWord M P full).reverse else sourceWord M P full)
    (face : Incides (D:=M.diagram) P ((Price.slot p) back p.a) ((Price.slot p) back p.b) ((Price.slot p) back p.c))
    (available : PhysicalCredit M p.ring.debit) : False := by
  let B := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn (show Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1 by omega)
  let c := sourceCode M P full
  obtain ⟨R,ports⟩ : ∃ R : Rim (original M).val p.ring.k c, ∀ a b d : ℕ,
      Incides (D:=M.diagram) P a b d → Incides (D:=(original M).val) R.P a b d := by
    rw [size]
    exact source_with_faces M hn hb P full B zero
  obtain ⟨f,fa,fb,fc⟩ := ports _ _ _ face
  have ck := accepted member
  have h := conditions ck
  have debit := debit_of_credit M R available
  let z := Individual.MinimumPlacement.points M R
  have upper : r₀^2 ≤ (radiusCap:ℝ)^2 :=
    pow_le_pow_left₀ (show 0≤r₀ by linarith only [M.above_fifth]) (radius_bound M).le 2
  have actual (i : ℕ) (seen : R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P i) ∈ f.val) :
      sqDist (originalWitness M f) (z (shell p.ring.k i))≤r₀^2 := by
    rw [show z (shell p.ring.k i)=originalCenter M (R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P i)) from
      shell_point M R h.small i]
    exact physical_face_rod M f ⟨_,seen⟩
  have digits_eq : digits p.ring.k c=sourceWord M P full := by
    rw [size]; exact decode_source M P full B
  cases back with
  | false =>
    have same : digits p.ring.k p.ring.code=digits p.ring.k c := word.trans digits_eq.symm
    have rods := Individual.MinimumPlacement.contacts M R S A empty h.small
    have install : Contacts z r₀ p.ring.k p.ring.code := by
      refine ⟨rods.tight,?_,?_⟩
      · simpa only [same] using rods.face
      · simpa only [same] using rods.inward
    exact bounded p ck z (originalWitness M f) r₀ upper install (outer M R) (core M R h.small debit)
      (fun i => by dsimp only [z]; rw [Individual.MinimumPlacement.pin,pin_unit]) (joint M R)
      ⟨actual _ fa,actual _ fb,actual _ fc⟩
  | true =>
    have same : digits p.ring.k p.ring.code=(digits p.ring.k c).reverse := by
      rw [digits_eq]; exact word
    obtain ⟨y,rods,unit,floor,own,central,shells⟩ :=
      Individual.ReflectedPlacement.measured_reverse M R h.small h.total same S A empty
    have leg (i : ℕ) (lim : i<p.ring.k) (seen : R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P ((Price.slot p) true i)) ∈ f.val) :
        sqDist (reflectPoint (originalWitness M f)) (y (shell p.ring.k i))≤r₀^2 := by
      rw [shells i lim]
      have keep (u t : Point) : sqDist (reflectPoint u) (reflectPoint t)=sqDist u t := by
        dsimp [reflectPoint,sqDist]; ring
      rw [keep]
      exact actual _ seen
    exact bounded p ck y (reflectPoint (originalWitness M f)) r₀ upper rods
      (own.trans_le (outer M R)) (central.trans_le (core M R h.small debit))
      unit ((joint M R).trans_eq floor.symm)
      ⟨leg _ (h.face.1.trans (h.face.2.1.trans h.face.2.2)) fa,
       leg _ (h.face.2.1.trans h.face.2.2) fb,leg _ h.face.2.2 fc⟩

/-- Every rotation and both orientations of the same physical mother must
pass all 1,121 original single-cap price tests. -/
def Restrictions (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center) : Prop :=
  ∀ (start : Fin P.size) (back : Bool) (p : Price), p ∈ rows → p.ring.k=P.size →
    let R := Individual.CyclicPlacement.patch P start
    let word := sourceWord M R full
    digits p.ring.k p.ring.code=(if back then word.reverse else word) →
    Incides (D:=M.diagram) R ((Price.slot p) back p.a) ((Price.slot p) back p.b) ((Price.slot p) back p.c) →
    ¬PhysicalCredit M p.ring.debit

theorem restrictions (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (empty : originalRuns M w=∅) : Restrictions M P full := by
  dsimp only [Restrictions]
  intro start back p member size word face credit
  exact physical M hn hb (Individual.CyclicPlacement.patch P start) full zero S A empty p member size back word face credit

end
end DiskCovering.N30.Lower.B17.Base16.B16.SingleCap
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def ConditionsAt (j:ℕ) (r:Row) : Prop :=
  r.k=j ∧ (digits r.k r.code).sum=16 ∧ r.rodPrices.length=48+3*r.k ∧
  (r.rodPrices.drop 32).all (fun p=>decide (0≤p))=true ∧ r.diagonals.length=16 ∧
  radiusCap^2*max 0 r.budget+r.diagBudget<(den:ℚ)*jointFloor

instance (j:ℕ) (r:Row) : Decidable (ConditionsAt j r):=by unfold ConditionsAt;infer_instance
abbrev Conditions := ConditionsAt 10
@[no_expose] def checkAt (j:ℕ) (r:Row) := decide (ConditionsAt j r) && r.system.schurCheck
@[no_expose] def check (r:Row) := checkAt 10 r

theorem entry_checked (i:Fin 6513) : checkAt (entry i).k (entry i)=true := by
  have ck:=table.property (i.cast table_size.symm)
  change checkRow (entry i)=true at ck
  obtain ⟨conditions,schur⟩:=Bool.and_eq_true_iff.mp ck
  obtain ⟨_,_,_,mass,legs,prices,pins,_,margin⟩:=of_decide_eq_true conditions
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,mass,legs,prices,pins,margin⟩,schur⟩

noncomputable section
theorem excludes {j:ℕ} (r:Row) (ok:checkAt j r=true) (z:Site→Point) (s:ℝ) (hs:s^2≤(radiusCap:ℝ)^2)
    (rods:Contacts z s r.k r.code) (unit:∀i:Fin 16,sqNorm (z (site i.val))=1)
    (floor:(jointFloor:ℝ)≤jointEnergy z) (outer:cycleFlux 16 owner z≤2*s^2*42*(triangleCap:ℝ))
    (core:cycleFlux r.k (shell r.k) z≤2*s^2*((26-(r.k:ℝ))*(triangleCap:ℝ)-(r.debit:ℝ)/1000)) : False := by
  obtain ⟨hc,hg⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,lengths,prices,pins,margin⟩:=of_decide_eq_true hc
  have valid:DiskCovering.N30.Lower.B16.Individual.Valid r:=by
    refine ⟨margin,fun v=>?_⟩
    have pos:=schur_physical_nonneg r.system hg v
    simp only [DiskCovering.N30.Lower.B16.Individual.Row.system,List.map_append,List.sum_append] at pos
    unfold shapeEnergy anchorBill jointEnergy lengthEnergy atomEnergy
    norm_num [den] at pos ⊢
    linarith
  exact valid.excludes z (shape_bound_of_bill r z s hs (rod_bill_of_prices r lengths prices z rods) outer core)
    (unit_anchor_of_length r pins z unit).le floor

theorem excludes_joint {j:ℕ} (r:Row) (ok:checkAt j r=true) (z:Site→Point) (s:ℝ) (hs:s^2≤(radiusCap:ℝ)^2)
    (rods:Contacts z s r.k r.code) (unit:∀i:Fin 16,sqNorm (z (site i.val))=1)
    (floor:(jointFloor:ℝ)≤jointEnergy z) (d:ℕ)
    (rate:r.debit*r.corePrice≤d*(r.ownerPrice+r.corePrice))
    (outer:cycleFlux 16 owner z≤2*s^2*(42*(triangleCap:ℝ)-(d:ℝ)/1000))
    (core:cycleFlux r.k (shell r.k) z≤2*s^2*((26-(r.k:ℝ))*(triangleCap:ℝ)-(d:ℝ)/1000)) : False := by
  obtain ⟨hc,hg⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,lengths,prices,pins,margin⟩:=of_decide_eq_true hc
  have valid:DiskCovering.N30.Lower.B16.Individual.Valid r:=by
    refine ⟨margin,fun v=>?_⟩
    have pos:=schur_physical_nonneg r.system hg v
    simp only [DiskCovering.N30.Lower.B16.Individual.Row.system,List.map_append,List.sum_append] at pos
    unfold shapeEnergy anchorBill jointEnergy lengthEnergy atomEnergy
    norm_num [den] at pos ⊢
    linarith
  exact valid.excludes z (joint_shape r z s d rate hs (rod_bill_of_prices r lengths prices z rods) outer core)
    (unit_anchor_of_length r pins z unit).le floor

theorem excludes_split {j:ℕ} (r:Row) (ok:checkAt j r=true) (z:Site→Point) (s:ℝ) (hs:s^2≤(radiusCap:ℝ)^2)
    (rods:Contacts z s r.k r.code) (unit:∀i:Fin 16,sqNorm (z (site i.val))=1)
    (floor:(jointFloor:ℝ)≤jointEnergy z) (o d:ℕ)
    (rate:r.debit*r.corePrice≤o*r.ownerPrice+d*r.corePrice)
    (outer:cycleFlux 16 owner z≤2*s^2*(42*(triangleCap:ℝ)-(o:ℝ)/1000))
    (core:cycleFlux r.k (shell r.k) z≤2*s^2*((26-(r.k:ℝ))*(triangleCap:ℝ)-(d:ℝ)/1000)) : False := by
  obtain ⟨hc,hg⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,lengths,prices,pins,margin⟩:=of_decide_eq_true hc
  have valid:DiskCovering.N30.Lower.B16.Individual.Valid r:=by
    refine ⟨margin,fun v=>?_⟩
    have pos:=schur_physical_nonneg r.system hg v
    simp only [DiskCovering.N30.Lower.B16.Individual.Row.system,List.map_append,List.sum_append] at pos
    unfold shapeEnergy anchorBill jointEnergy lengthEnergy atomEnergy
    norm_num [den] at pos ⊢
    linarith
  exact valid.excludes z (split_shape r z s o d rate hs (rod_bill_of_prices r lengths prices z rods) outer core)
    (unit_anchor_of_length r pins z unit).le floor

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "r₀" => optimalRadius M.count

theorem physical {j:ℕ} (width:j≤12) (hn:M.diagram.m≤30) (hb:M.diagram.B=16) (P:Data M.diagram.center (originalBlock M.root))
    (full:originalBlock M.root=interiorSites M.diagram.center) (zero:Classification.B17Profile.Outer.SeventeenProfile.ears D=0)
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅)
    (r:Row) (ok:checkAt j r=true) (size:r.k=P.size) (back:Bool)
    (word:digits r.k r.code=if back then (sourceWord M P full).reverse else sourceWord M P full)
    (available:PhysicalCredit M r.debit) : False := by
  let B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn (show Classification.B17Profile.Outer.SeventeenProfile.ears D≤1 by omega)
  let c:=sourceCode M P full
  obtain ⟨R⟩ : Nonempty (Rim (original M).val r.k c) := by
    rw [size];exact Individual.MinimumPlacement.source M hn hb P full B zero
  obtain ⟨ten,mass,_,_,_,_⟩:ConditionsAt j r:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have small:r.k≤12:=by omega
  have credit:=debit_of_credit M R available
  let z:=Individual.MinimumPlacement.points M R
  have upper:r₀^2≤(radiusCap:ℝ)^2:=pow_le_pow_left₀ (show 0≤r₀ by linarith only [M.above_fifth]) (radius_bound M).le 2
  have digits_eq:digits r.k c=sourceWord M P full:=by rw [size];exact decode_source M P full B
  cases back with
  | false =>
    have eq:digits r.k r.code=digits r.k c:=word.trans digits_eq.symm
    have base:=Individual.MinimumPlacement.contacts M R S A empty small
    have real:Contacts z r₀ r.k r.code:=by
      refine ⟨base.tight,?_,?_⟩
      · simpa only [eq] using base.face
      · simpa only [eq] using base.inward
    exact excludes r ok z r₀ upper real (fun i=>by dsimp only [z];rw [Individual.MinimumPlacement.pin,pin_unit])
      (joint M R) (outer M R) (core M R small credit)
  | true =>
    have eq:digits r.k r.code=(digits r.k c).reverse:=digits_eq.symm ▸ word
    obtain ⟨y,rods,unit,floor,own,central,_⟩:=Individual.ReflectedPlacement.measured_reverse M R small mass eq S A empty
    exact excludes r ok y r₀ upper rods unit ((joint M R).trans_eq floor.symm)
      (own.trans_le (outer M R)) (central.trans_le (core M R small credit))

theorem physical_joint {j:ℕ} (width:j≤12) (hn:M.diagram.m≤30) (hb:M.diagram.B=16) (P:Data M.diagram.center (originalBlock M.root))
    (full:originalBlock M.root=interiorSites M.diagram.center) (zero:Classification.B17Profile.Outer.SeventeenProfile.ears D=0)
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅)
    (r:Row) (ok:checkAt j r=true) (size:r.k=P.size) (back:Bool)
    (word:digits r.k r.code=if back then (sourceWord M P full).reverse else sourceWord M P full)
    (d:ℕ) (rate:r.debit*r.corePrice≤d*(r.ownerPrice+r.corePrice)) (available:PhysicalCredit M d) : False := by
  let B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn (show Classification.B17Profile.Outer.SeventeenProfile.ears D≤1 by omega)
  let c:=sourceCode M P full
  obtain ⟨R⟩ : Nonempty (Rim (original M).val r.k c) := by
    rw [size];exact Individual.MinimumPlacement.source M hn hb P full B zero
  obtain ⟨ten,mass,_,_,_,_⟩:ConditionsAt j r:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have small:r.k≤12:=by omega
  have credit:=debit_of_credit M R available
  let z:=Individual.MinimumPlacement.points M R
  have upper:r₀^2≤(radiusCap:ℝ)^2:=pow_le_pow_left₀ (show 0≤r₀ by linarith only [M.above_fifth]) (radius_bound M).le 2
  have digits_eq:digits r.k c=sourceWord M P full:=by rw [size];exact decode_source M P full B
  cases back with
  | false =>
    have eq:digits r.k r.code=digits r.k c:=word.trans digits_eq.symm
    have base:=Individual.MinimumPlacement.contacts M R S A empty small
    have real:Contacts z r₀ r.k r.code:=by
      refine ⟨base.tight,?_,?_⟩
      · simpa only [eq] using base.face
      · simpa only [eq] using base.inward
    exact excludes_joint r ok z r₀ upper real (fun i=>by dsimp only [z];rw [Individual.MinimumPlacement.pin,pin_unit])
      (joint M R) d rate (outer_debit M R credit) (core M R small credit)
  | true =>
    have eq:digits r.k r.code=(digits r.k c).reverse:=digits_eq.symm ▸ word
    obtain ⟨y,rods,unit,floor,own,central,_⟩:=Individual.ReflectedPlacement.measured_reverse M R small mass eq S A empty
    exact excludes_joint r ok y r₀ upper rods unit ((joint M R).trans_eq floor.symm)
      d rate (own.trans_le (outer_debit M R credit)) (central.trans_le (core M R small credit))

theorem physical_split {j:ℕ} (width:j≤12) (hn:M.diagram.m≤30) (hb:M.diagram.B=16) (P:Data M.diagram.center (originalBlock M.root))
    (full:originalBlock M.root=interiorSites M.diagram.center) (zero:Classification.B17Profile.Outer.SeventeenProfile.ears D=0)
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅)
    (r:Row) (ok:checkAt j r=true) (size:r.k=P.size) (back:Bool)
    (word:digits r.k r.code=if back then (sourceWord M P full).reverse else sourceWord M P full)
    (o d:ℕ) (rate:r.debit*r.corePrice≤o*r.ownerPrice+d*r.corePrice) (outside:OwnerDebit M o) (available:PhysicalCredit M d) : False := by
  let B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn (show Classification.B17Profile.Outer.SeventeenProfile.ears D≤1 by omega)
  let c:=sourceCode M P full
  obtain ⟨R⟩ : Nonempty (Rim (original M).val r.k c) := by
    rw [size];exact Individual.MinimumPlacement.source M hn hb P full B zero
  obtain ⟨ten,mass,_,_,_,_⟩:ConditionsAt j r:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have small:r.k≤12:=by omega
  have credit:=debit_of_credit M R available
  let z:=Individual.MinimumPlacement.points M R
  have upper:r₀^2≤(radiusCap:ℝ)^2:=pow_le_pow_left₀ (show 0≤r₀ by linarith only [M.above_fifth]) (radius_bound M).le 2
  have digits_eq:digits r.k c=sourceWord M P full:=by rw [size];exact decode_source M P full B
  cases back with
  | false =>
    have eq:digits r.k r.code=digits r.k c:=word.trans digits_eq.symm
    have base:=Individual.MinimumPlacement.contacts M R S A empty small
    have real:Contacts z r₀ r.k r.code:=by
      refine ⟨base.tight,?_,?_⟩
      · simpa only [eq] using base.face
      · simpa only [eq] using base.inward
    exact excludes_split r ok z r₀ upper real (fun i=>by dsimp only [z];rw [Individual.MinimumPlacement.pin,pin_unit])
      (joint M R) o d rate (outer_paid M R outside) (core M R small credit)
  | true =>
    have eq:digits r.k r.code=(digits r.k c).reverse:=digits_eq.symm ▸ word
    obtain ⟨y,rods,unit,floor,own,central,_⟩:=Individual.ReflectedPlacement.measured_reverse M R small mass eq S A empty
    exact excludes_split r ok y r₀ upper rods unit ((joint M R).trans_eq floor.symm)
      o d rate (own.trans_le (outer_paid M R outside)) (central.trans_le (core M R small credit))

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryData

def keys : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨8210, #[⟨8210, r"0^8S*0^7vi2;qrPGaC~R098~oe~4sq%&GzfDMPf:3WC(Ire3(adMV_ryfPtXVA$ZYt(0!riYltcg2Kg:W5vV6!jui-L2[_5cyng47FD/lOs,ia3&UEp.d2UPUe+*5D6&a/Wn#q_aQ1a-ypVd)@MyRnlnP5yMS+bXQsM@n!A)Rwv07cVDIB7RWueB)jFW1X95CckO9zFhmWo,T0CKjfYaAUBL&F1/$u7A;Ec7J!G:vKyR:Ahl8Eq@~[W!IC#(]_)LLnS*V#+m*SK-B2Fp)1rVfKpwf.fvy7Pd(!pAeL[bVPn2mhwSx2/l~3k&hW68f%n9=oiFI2q5sox@N^HG:KpaTozV@m$z(_Xz?uN8x++-mRKGfSh!JKwc;:zJYa9_1vL.CMn]In6&1.]D3C5]31cIO4QCIG2#TPh6SfG55L*)v$k#Ce=IxdlA(.fn$i$HVs_O)KvO*f8+Q%i9Eh~8CM1x!q639o2i6oXSW^eZ$wmCSlBFSkof.B9;V4nxvMXuuk9AgXE;G$Xn$t1DHeiW,#K:#fLV?Iz-ER$Tg74hwvejXRqEn:&*Q3!n)G$J#[jVvD2vT.W%LFP8KB9MU)CBqhr2Nk4yv^,~2h:79YMg@]WO9cf/Z+af3D+/b,2-%dtY7m;jY@a4cBoi$SK?Eg6=[r/igj7bNK^cf;[0)6~Itj;qBM/fW*g%^&&=nN[BI^i0d6K092ntyNf^6D,-E^EzJ~Bi.#4P:n46JgBD6m9J4~%73X%tp9kTZuAKo,&v-mJkF0@7S7SBqt:qSm~ASXFC8cFM&8/FB4;O]]F8A7qRQArc?:Bh4zLtWVhLDAYZ&A4LLV]4gd2Q6u1ivJfi~ECi[UDcLn37X*ljx9on%nnq:uH&qpld56ic6;vjMN+vPoKOV@Lt~*46J_V-,rCFGClB(*GpvsW;+44FMhsGsgCInfoD64iLYO*~Q%B+nI)~!_vxsk=2;4]&XA.#n9h#^_nj%wU7Y^6.lh[o[7f-jA/QpzRNQL9#23YJ1VDi.=$jd/q;l3x/1-FVBZBT@@2:RuWVfU[5xT^?JejTvR(vtR7PAcf)DVkp8X5&p3Uh(OZfh4w*mLKVUQ0Rj:.5b?]L6kvb?C&&Q,0zn55q!2R%0RZ4f1yM^x$r:CL,t0&aWMarigm^)=RbtV+n#G$]#-_42bOhdRvt*YdTSv+jlL)22VFPOsHLXII!y*RK5FW7xMN05e$s!+c1PHA~2eBbg?@*K^mp_[EA5%xLb?Pps83D[KD;^,E4KZ2,VJw0%ggBSCBE%A[$#^l]TZbb4C8Q5y%=[Wc)ucoQWiMSC6hhb#N5,]i#S%+e7B%PtBE45svgQyu6hdr@8(u3I!33hinJ9%0p-(eR3Q]Quv_9Meh.WZtr3@F#33h=T-XWZuhrmoA5MmbKs7PQf=vSm6L@oBmNn;rzfbl^,ky5P;Y7@ZJgAz!p;_9TILW/l?7lMwLJ@t]WV8Grws$SA5RG=EE7nLZdQvFSM#+9jaCOswBzYGfj5N-:2))FcN.LyGyBiTnD.SijDBRA;JRz)HQ%4~[)4QrMKp?,^pNuz.G5/IZgD9fr#l#6SdRbs7!wqX&Qdlf1IM;baX2n0sJ7;RLQREQGK$S]r)XazD0]cJz9fg3/x3P]8VltK%JFa--Zfl*;ip(j+LFi(&Z9BUB*//Nre1:lUHgQ2ZrmPQ.GW)w_ik.ie&s4!bvVqC_YXxJ4dc,ER7AwD1qZx.=mKnO0~ijw4EmuS.hjoEdqnoPWM5#rfI0ObDHU=!#[WCOrMLKqv~A,Y6BEvl:H]tzITu=Gn/gbKt~7(tLdMeE_6NTZCB%=4-iM&kJRg%B+kNAwzlqAmeY3;qvpC$0$w@5@dykBU&tZqF;bUmVCTN^j[lW[;~2(PZMgCe0LB42xa^D.jcNQHU0rPsj.zhQ$%L;Q%gwjcpq[5el.46XzXVh(PwzzTQ2O)WH&xu;1jBKpYUYg[ts%m0._%qOzH2wcK$C7T]~cc2FK:Y;dgwvZB#-C6s8$Qf+d~#TsQ=V-LbMRvuY)(BjLLu=rAB3;Tt+P:=DnXn]k3S0p9[YlAOc9A_o[nR1av8r4^fK_8S@Z2nb6d$26bAsSW]WRQ@)OpGB4S(*ewVibV]08n8eg$-!HX9NMD5FjiF-sAh!8p%W:S%d_7g-[?g5q@Y#y2a-=eWDWXF]nTx5.^,onkL#pZoq/Y2oui2*3l6/tc]!l#daK5j]$WZ5RNhsa^qE=1.U,6Bw]#8hQv=zeD@v^-4rWa!u2YOV9jOthyYZ+44]J-z)WfMFSP*!qChmz2uj5OKnx%Xm0_X$1o(%=-vobhHPp2sFAEBaSDRAxKww20(u-M,S@HCzuV9Wr]0P:9BJLz2*N_mrG0TPl1DGHPo,)tbLO&KD3K$jKK%T%Lth~eo97g09F+DFOIcCvPXLd9&(8Xd)CKu@eQjE+X5LQ-8fRA,)c~%0;1EI+r]0e260D]0E2m*qennWx.0s/ljAuvFo23Zc!r4WybuBbw2Rjgk92Pzj81@?i%*fL,W0zVPKQep_ZSBQ(B)[S[gMTCT5Zjr]3V#YumTLlYifblq@XvrmelxWMX7PN_%T^^Y2u3SLmp&rD)hBj!6By1EHOu8sff^w?T4dyJkL.8/%z(A@@Ace7A-Osz9q7bSCfx#Lq2;zvOfZdQ77/jsKL;h[40X[rCARGt[fGc[LvLz7!poFL(N.2ds-MmBQTn+hSis+Ddk7Njz2!pC9MfvLDxh)PhBP)2S89r4JzYGfjnnfsKvnxYmC3Jre8s!oyWOZ]TBQD=%OC%n_6dN*y=:x/[f@zv)#6t-jc4A6Mh!O&Tx0#O0W+16vkprk8v1J0K#2@Xrxfkeb%1KhJh$IuJBHzcWwxER%jVr?V0YyKzBcX?aB2Fr*B962wDtscjG@]$A+eK(/g)zYqK&oRIrYKYXF%nKXDkgli2U%6=6%/)wfaq&g!3qMh1zki$qBV?gsZRn/BRDc71p#awNU)y_$ke1F6-T+A-zb_~yirmGh^8WeQWvf(kbwXpfGuOhXcOiI5hW7/jEabgM,?3M7)TH#9:FF;t6!m:2.MQl6N,v72j7ez+X4ud@A;p~5k3M0#-hYcz:G,x2$2FXIJTlv?boazXRE]=Vp)415Qy-M1u*j_M1sJ)GG7$DX1HM%1X#yZxY8N_E2VF$Km$QGSk/1,dmv6J)Dgl708o,~1A]FQfw,131O~+jKxzx,cY+*NfFUjz,cCD*9L&nl0a8SPQAiQN-=xX=UkmajMRP@l0dPThUIYt-ztNXK5&Z@l!VT$Mtf=mt:OUHhVpWl(a$$$5uU7/*#!.4c2]r/yj-be49=n&wO,6o6HTJ6ZrIPQ0#TzjbA%G-:F[$Y@$R^,^(P^iioq$9n7RKg+M3](ODw=R=s_K%avO58hFz7fKT2:c?sIW1pWS5U_F:isC1!pR(GsUc81PVc4m(UOamQ!buY(y,GT(L,1huE/brBF1PrK+W3seGw$b6~MV:hkuHUx$p7YDTy+q9zbL5Ikm7#wkP/sPTNlGr%kaM[H9u?CAl1%?y@?ut02JF~@wG0f7pOH9*M,QHUO^yI#?PT4p@H6,FRXqGd2UPZ^-f5IqE4RgA*4vx+T(Di].OXoQgNt[1NvtRRJUIfBUtow?)_6iE0Z8G;Q$maT_20=P%P+X)b9jvC1fGBwHG@Bq,Mvndcyi8PZaGPc6NSQs/Tsv+YE=e-HQy09tL.T&F?7qRnNy_:cSTspc1^1e!yilmQ573i!Uz_l,K:L9EOZlbWnuzM/G#a.k2Wbx%$7^@ubENgb9$TAfBR.U*~A:.(.D1:4Jl]!^7A^K)k-^NF?ix?0n&:]f:LT1!j*uOYjODKyejdDU7%PSq#bu5R=5JoITguh6Vfdk.vtS7@*5ZMSaM2LVWLKw(XcLELo$RSt_VgL^GFqG+*ZE-59lCq1-!4fLGK!jCN3GojQXin8,4-UxJQ7EOlg#K45my]3ET*)0nha]j^fRXu^2wwt%ZMGtg$_(4C7QKuMI;gG2P-o=/1PFhX/c1;sc:#abC1I2FA~4Y!eE7ny86vzyLx!Q]m$D$ld%T%hQJZ5CD1sg@Dnc/aLtMim(IL#J@%R4lkH=mA5brxJL(I]VZsdK2BH0AtN+AtP.-X+;Mz2IwSVKTjGPtZE3/:&;WIiG6hp.AK6J[OxLP$g*i4cj]f&svYAT%%%38A!TrU-aRApuxG5mX2O2v#5jnFs~~%0P$=!(l!oCD-xkFH*F)@04&@j[G&ZhzJFuivSg[$N.9$4*=afK)%!j0*L@AC;NC]!2mFT6Lp9;C1O4#IDyb8.nrGja(zo0nAjJF!bSKHWG8+lmsr;2P$fECtzy^nT(eHE.G8)6f_CaJAb.!74PpRRK$0XR0sxno$OO*90tk:t5Ks~M!3ovoAkk(85IK?JKzs/2a/3xmfeHD3MPllL./t:&X:v9p7GS&h=9/q6FFObZ5)m&y6W]!caYDcm5/]f~mL!q~tICu%DvFg1g;Q5CLRv@u%L8hRh!BpeV4pe*w#4_B209wTDuP1SK4CHl?0#Qg5dg6aX4Qg@gBll.Y_5(dj.^$i%UiYkdjb##2%%Moej;z,fe4bcGL1#HfXEYVhqq,Ej4CTyBd4GjsCid]hL$(g+&?g3yemN8(*/cNf#Xt#n$wJx/yEFyjZ&eH$gc].py;!7;6RZ?R^Zv~N+/a9=Z?Hls]-z;JRXKLEP2Aq9&!ak#8P7N#N9@0.~X[&GK6oXpg[0J5ntIDmB:IA2*Lnh3__Q_2nh;Vz#@46f&##b?[i)nkcB7]-&F0~HWal1m$i.NIAa-r26YrId2dyg0[SYvO3-Z;T?^%wg=t8dEQod%;8s6O9s+!YWoV*95HW,[h$wY/8se~m1(U=h]D:F9C.PG]Ljw:%6+-9Xo+[bvSFR2yh*/seTo:+ZKd%c)zN=?nSajjv=UdnD0k9t[ks[Pj4THq;4QkN]tO?R24/SXqp]%5)sW/TLHLAL*#:@lcaok~0,DH*o-K+zTfVc=7=EHK0?DgT8#,-hP$lB2G]*.@ZQ,lMB:L4x:cmpbZ!])K6EDDe$V^czRI:Y9DIjn1uzl^(=0t94]#o)LkWS20*Dyr+H(uI!M0z%Tk#so_qE)1&*;.zjJC^]PZ.f$lvf4MITgcVhdkUInh1JFqbflx:D0eEOni:xyMJY)o7QOZmn?4nYzs:16I+:d1(KrjOT.VVnqAS4C.hmRWyXdDvA=xH7q^G)uwBJecStyv_)E:wab0Y@B*mQ@%TxQ;bYXw0rwApSY71OT82T_)yLSk%9AFZ=-5SkEvBNQb[zfDl*k0p;(Z6(Pi5h@UbR(UH*,S[_sS/0BBXCF)R/PzMaNaC/n-z=.+GAV=;4$4VgpY?PvNN(cjj*o6/y/XnvSJ5EF*+c1DAr4cgeWKE[USUxZ=gh)gVrPac#JU[hGpr]g(D1f65AW%DS7C=eM(mo.!nMKmbf^YJR7bXT@(kxGx./9UW#Rw#0kO6[hjR/?vUP2S5APN-*xVohxEo~=*(CXwMzi%lJBD6#xVmsk5SkXY1WIf3hSQZ3Vu~$=(K5JV;LvaG~VLF&EkZ0w$q#_L@c6mbOBBVga0g!/,B82#dXMzb/4dsKd]2#/Y0,Sn;&L?N)LSza0jIk6jnFQ!G-D9OPsJbX7m;%DY!dt/#C:iF;EP(KlVI~9yAT:m04GxKkr]pcgr7nOZk&Sp:QUIck2qKvXfzTk,VQhl2g#p?PYojBO0+vzyfygzQ8p0-PB!/?g5TUmfDNUc^oL)9KrAB=s2n;Jc9b9VBWFW8z5hPClAf5_mfPw^2hXP3OSdfzfHh9^cDpfApkx@i(1T1bWSdtJV3lLBu#BBj8SR^E;XLgW_sv3SEbp3Q,G?j#aFgOPaR6tx5O2i1v7VF4Cff]tN-Ye,lU]mBjp;X5RiUEQJ35$&%=SDGcf1;MJAzR&nx%?TEn~nsx2XiwDu=V2VPaG7I6*I&w3HXZi2iQVrp~Y/h5RNfZ0Y8wBt!-/O[wF]QLW*U[G6L%s]8fm;1E7%s6mghQXh--*#.8eHD1pJk4(60E#X/xzfPaFzlm5V~#=7vVU@]I:gc.=S5eS8mBLE1aC-):X.G:T*k4Y2/av_$yk.23@Apl6$,^P#,l#L5A,Ve_+K@M?%MMlI8M%u)D$iWw^34zFnM3=nceFg,[mH]Y)h/doy5JClL!hC:CKuH0z9ehYb3(rYC-Fw9+#biP(N+K0y2*-Hz$q[DK,n:6*SmuqgVN+bQoUY:bU^/L)GqyuMMwTN4fTqM+Q3+B+FjivHOSWMKVHH6I[SQGsh+7LSvexYqk)ivF&%[l-$^LPf;O#.YbU-P?Ko[UE3-$RTxla,H1m:]ipNNBk[B+O,sRNCR$Gf$O(pQKgAb3PTTSbB7ZZKp,M1T^@mk0;ifgAe_5K.&-G!Rg*YTX;_M%:7eM0YZXFpP%mw+dtE5JeV,0QhlGkHq0?iCsX?4ki;@NU/zu&XKsW5Q@vt3Q$1Ey^M_MBQtRz9_3At9_spL(+CHF0Y[Wdgdjl&426&cM;%aYkn!S(Dp50xKOWdW)VV~6B.iBj/%%CN3Bv0d),*gK1$OiJ5EfLDRsBB@]~2B&6v0B[@7F%EJ^LiYK41=FNDk&f2;RLgL;AXGJ00dD&.2800$YeDb%Y,Sfj&S=hbssH5it=ozCduF;LB3IwA2gF-:Hlcj1LsbZ-%R;f-.2fdGiP00RzBHG^(=#MF65eAPNXI74Sd^D+H)PT;;!-p$xy21:kAtRymhD%34x6Cs;xx,g@5#vDfuMQA$9u3m@gFF*&g*t5[t.DE-XaU;6*O0tldj:%)?Qytc26fEVm*.N[J(ppeKT2sQ!=i4dHLk?PCM4^xdqB%waTfY3lvVFUsIprmDx5EcRh4d@55N*W_QFW~@&7x2R557Cazl2nKZ0t-ImGvZ2yD8+sv!5f*P/=IA_jrd;+#UtXS;Lyk.+]gF:2A:_KNAc[fqK?.uG=;yP--_=I:LLJmSTUOe,[+616Y&X5PsjNrTq5ieSVCMBD#9C/#3ck)/[cbDgX9tMH3YQm=-l2g5HIvx/tM9HA[v4XU5auZRR1uD]3yXkdK^RDK:=HJppWV-MAKXXj.tLoGQ^;509k4-0v.S+h$tYGPh.draYoD[QH+A9k!D#?MzIPH&d;6YbQHJo1M#)k#.@H?Y%Z~2T$V-YM-s]G!M$CDKO.#YFhJNapbtU,cM-&Z+~X,Qm1JCAR90oN@J=gBgWg?nDge9?07b@TKGB3C^1=iwnSn-oZ]vt8Fs%xau)D5Wcesxdzsp=r!qBITz]d~F1c2ZR;ZyXl=RC8&tr][3z]b8K7&fx#q5_d#KjKKlm?YCQ;81mABGzE$fP,50N.d_?5([7yeAfaX:yRCSc2Sq:-yeE:1?$E]Dp/[8qlk12k8v0#Y%BoHi[E/Lfvl1/#_JV+B_*$+9&a4h$fNObVvK_5hXz%BWS&_.I=~EP!lJ~0emc9$h~EgQ@$cL]B0*~eQC1Nz0z_J_1Igw=iqMLzqVy;5D$2L]VBd_@9[ewN.OTo3h5xmu%9b].F!EU(fE+k_L4w#llDKGh0+c#Y3MjHEubzG*R1]pGTxU$^0bsq15ELF#RiO=5^6-hV=$3S]1OQ+9]![/#2gI%j-KvUDKa5czP*707S(OFtMv/);SeMLkFV_VI(;20vYg!-s]/xufWC.P.u?/E!#,JdASkYb$KVdK:JpfT[7SSQdsKj)~0)~P505K4G1%wV?3=lhAW:AebIM;7HOHzU/k;.]xF92R;pT#oB3t%p1ASQ2SX38*!DHY)J[qF!if+_ENG@jY@(e^u@ds%f_7gO;b]8rBqa8[#eKxiqb]d*z_)-[s-N+Fm.5co!.HQ1$j13ln]NP:]1NCSY1p=e?ukPsFi0r&7n)2;W%D78?qJy1MA#7M62=KhhLQW3($3)Kbu1oSW$d2^zTTpSzyqbT%Pm.I$W^D7M/E(rb;50Li&@(9,]3Bcj~00"⟩]⟩

def claims : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨8210, #[⟨8210, r"3jtF=HUU7A1?)(s41f#&29E_i437+uLH[Bt3,2%g7yk;JHUBVxLVyMD7w]y29*,W75[aj6DgPLN9q;3uDu74,Dew_I5^2CoPJlLm2jFY_5$@T3Hji3:7:@)FBmWWqQ~x9H7w-YKBk(GZJdhZW4GReX6cP?(R8&M$KxAStEjOS~L11$DvoW*h/r]_xIn2hd1C7I44+W4pz+x:+8vp@WkpPoO]XowDuvvSv2MuK7cm#uz02nYo0:ET[eg*(6fb=dEYk#e-7jDASfzx901%a6t?#BBdo(cQAW-8nO#C(Lo.]T6E/lBY=ZcuA[04o@*.e$_T7q%Dax~l*%kN[$/+FoD?)+,-502@^]22%hOTPnq]A%F$43;NScg#bJN7KCIn4FKPW,G~5yo7(S[Y.m_B(%OqI.vovv6Cge1LX1!yVWa:MmTlMrTa?^7gBT!?47Y#CEZYDGKLAZJ3-;Gv(g!dA0:QQb96oy[4~GY6Eu4XzwuCOoqe_&leMO)So!-3wzycwb,zog3a:pmB/pUkC;?pmT#2$hl/~.Zt4$v$8^Mvj(gVZbdUhn:[M!kRyum7L^0GuDs.N(BPKgQ12fQAU*U./08(AEGLu;F)B4*:=QWAeSomT$,zJAC&a/R?^VJl]Ttz.IycQnkn:[hlU~J7Xm#,xlzhvwY#+z([C)AZOk$AcQ17;*li?&SbmiW=^~P-P3_wKo7#kK/q&(3jz2A[r0=TN/GzrINy_-=!s*lIZS1_Rsaf:,#V~-K[Fp/gJAw*fB*;r0BC;11Hk?r2w(u%,@tT1=c:_T]onmlUm#cm9!k&kzcDU6fdB6R][_w;fDd0c0/wRVSFhozXa3Yex7q/_e!qUK87O]@hkSsU,S[DdvzkFDS3SP~-Al3cfO14_[B*grVOW6B8DC,m4*-6,7NHOZZ6l+z7La@aP)naB#8W?X=K[@;v:r$7Ef=Rr1K1!sS&$c*0C?aNAq^5!$Sedv8.Q[nw_k5~m.1V,%Lf33E5+h(L%0A1-N*b(0~9m;!5m[]5Gw#~#]5A%Xb3^bJPtbuB(NW@#$EtK8H:O-4xkMSCsQC8ugnMl.Ny]7z]*Pz8?DO9[?*7/0HLjSm*ffpMw,Yh1qxtCFywfw0*=[g&/:~]319#OR1!cig#i2oGyoV96;1F/Psj.uqvSIf9haH[Y)P[atO![dECR+ngkuZ/K?zcVC1ZdBy;4&MmCa9:sMo.jkpldH&-+~zg~j3y12R(?c?8BP:ds~Il_tg9WM5W*Gz.Z9cd8_GEBNbHy,eANAtKuE5E49X!37=(Kx6-kmGr/_2!Mb.Bn2x%ND7hTebZbf0CEb7dPF5&67w3stOMR5fv?*xBZtcz,XXC$5Hwr:Ohb%0gN($6BLOeG9X/ulpHI%9VxcUsU,#re]ePfYd+,JOU,RmcWFP[#6LtAol7KzTl@(E,zGBNy3Iz]V:hAm3UzKITe=]NEh+mKO,o1Tm@$=u?N[6w*DjO;v=V:hE)UES?[(tUFuYd^w*gXCJC(e!A6L$G[0$?@L?9@L_^FAZ*J;CMv2ZNA+^L-H[1VkQyY6yqD:eu#wAoc72H4A7E5B:N+=7M!/N6vq&fRKVJ1e_Bo8AB0K62K%ugu6r!8_fvAL-]D$A2pr@077r^=fEqSOuw)y%=%^N68%1p2^8j0ihJjHp(@CoqvELmcpV_EAtGch?Q/Brm!SRb0zl_*!A8G4U?n2GU/o7^ct[*,0yqKqsj=I0FVdGkZ?$uBP7=:qfInB^zbTv($K:pshNi$xJE6%PKl%hVY#/By[iUTkVc/B[7.#]cN9UvyKC/)n6A4dD7z5Oeh~PR990*7l4iCyN!v%zCm?cvVB2)-SgG^F=gbPI!v%Ob#7J^.O*UD94o7u3Og8bYLPsz6ibM&AaZGaRY4#;,(T3:@Yu$kA&L;sh*4+CLcD.P2mU[xCp,T%[75chyLK:%RD?pDH_j_7%Z]]Pg!!2N(Xz%(EdkN,eNtN#Gs@-2?$2q=R@keEI7.^a,(HG?Oxe*K?th!7em/Pd^/MG#7ddh39MtVRndHak)W;J@WEGz=]z,ah?$4=$Xz-?khV?sC4Hgw?B#@50.#nIOPt3._HuAC!cwKwTnJ0oXcgHd7*FN.e_U:4*XV)x~h904NcJViemnv=$^v[AHm+DJ%@6RcM:XK0p=DG$05@fA2DrvkUaK8G~UMq5:I!3khN^[5Pe;z(hX.+5rSmfgldV3c)u_7?4G(xwY5]EJ@T_4YYeGS*C#e=&R?&k(-0-0QBulIg*MLfGA3GXd]FXfdD]N058a#!Fm8W0c4C10IUMXFwg)H0wTD@7$S~h50G$xAi=sP1rZ;$7Ox-MK$eHJ3JydDLIft92gp!FzytyK0YU)qYXhwiC/fV?k]B#VGzvCn94-iIKw:X25VXJV36c1Lf*eAvfGRKo2mt?ng9bO^=aiET+[#++!CO#*5J~@m0l,/S0fZpI0XAF@n2FdRFcUa%#,7]#0oVdMfoMb&5oB%P-sC]YXaP1S]cqtSU]/$!g8^)(fEb$u7z/.[ptrzz2g!aQfD90*kHJX%FfBnVD;$?ZC7KOj0iXtGhz5ed2Y;iW0DxW&.AOr]7F_,o9G$ob/gJ4/!9j-g);5yQ2_0-^yL.D#pmfhX86fw;;jMw_mmzaJ#K_GJ0RTWWkeOMafBor8gf#[0]owugeNg/d=LyCz1-71x2!Fo,Z2[g:2oL[L01N-qCV-eNGeBR96)*wfBU2Hzx&Q#eLJ^f5g(SePj1KNQ)Brq*3/n)Gu;d&5/):S:bO3^QB.90lz$Q:$*_-G&U:*Raoo~HS!AsOy6Q%isW!^ey2+pe)s02?M@fS^bK_x!PD*yF][Ci/Nf.v@C=2Z00SsyT0.=xWyzNeGw=1z3YAcdMg3Gx6EpPT#=3,G;Fr[OG)J[3M?X:VLLU(zLmzDJyca.&u,ZvDie).1:F$drydNL)z:KNtP#y-Bkh.Uo_6e/-_ISUwj9w!Uxg:qdnH%r/#CK_!awB6z8SAFCpaJlhGd0m%E-zdb,idVr0Z(HUhv0+LSsMf3~tVBiT5[~@e;WdIrwa8F#ozyd*i-B+t#3.*;%A+#C*@e/m7%m-wW/zvoBJbIJ-?YjmpHo!u~DZiK;3tt;,yg:c10;&T5-N!.WDX.Sf%0L#r+nFR!00^mIAQS)sKq;Q63=aa4psm?vd]ltXq[g4R8[hHr0qAgA-0wPN#p:@Hel++jfy4xdSI-0E18A@6.PHF4ajisp002M%04x!Z4D+*SSp$Qz/a$R^1)lv;xm(sz3QT#)SSYrD0=!_F0psIwhzcFlz&b$PK~,1?))4iUK~/l^1Nixnh+IpMVu*d]5G*kREM=Ap1ti*,3cd#bYKTrEMSao0PaEhL0Jqnxez?nY6ETA4t)L~c$lkF(o9l)GK9UNSjtT3JkQVJ%M4mg_?OJxEX8q;,yo;mfNcBe3-tyNzLQfL[K0x3[0:lo$EGg:+6Jk)PmH-$iy&T^g-)R3EA]&y^c#L/?1ttxj5/,Kkcd7w?lTF~WT6&/cA5!3.iW5ZnPIx-;L0+?t7x4A[VDDRK1rJKTT$k2CvVwA8uZ)WOMBzVjXD;s]!u:?R^K30aX9XhuJ.]H)0JB%[%4GchT3]4609w8&sAGfq7E*Ti-J93=AA$:g3YJ1(Id[sJ!m!%F5Rn2CzwrHA^M&)ng?&mR]XiiHkOP0f]RE]yhK0Sa[?;]f$Y~%!ph(~fh.k/=tsyeGBVYw$(Rj!n&I^DZF5Ms$gS_QiB%R+09wc6fxuEb/0qYq8/:(y4fKhiYLTWxVCY~Vy3HrPeeZeUZ:b:]AB=c[]ClAYrFK=~=grHtge4znPCFb&2eIFg(b*1JX+5oh.EF7r7gno,[jA(cKu&]f-08$Yw8@.bgfCJ%_Lrfkcdm:6.4g]5&pqS7g1F!?Rcul+^/UNY)l7qop+Sh!AJZ;WEB[2US/zdkmmu%;.=krx,OoQb(*5Dctoxpba?04[Dh$,3qD;%Qy]vjZueei#t5I@?nbxqusfEeZofJ~T22mr2!6azp2]--0@L=%bk=#Y=7Nw$zNa,W$]:[$Eo5C=Qm,2l6/5WWEW9-x%,FUR[Ss2g&;#X.=Xd@ceeh1^g=@@yB_FW!p?0Rd(uynqX)iu1/$()fr/8EG]6!u(VS=iB]oRsYarKHr]gt.$z4cdc9s02v=$jSvt8*n^d$exld@r,sQ$qEKuthToy$AWhuS]R]B[SOfjAK-QSEM*qMKBn1C=,TD9s9=mEd3+4z1$$WqsI8wtwWCH*;J!BA2YvfDJItWlsA5/m:GQa;0VFds@2Z-mMfCBCafdBOq1AcG)3d+Ca,hluQ;QH=7&@n(106,,u@wWGG1Q7fG2KYcUg6ALlcE,182A~gs5r)QX9gs;@G_gE10ly;gFwB(@1&V.bG5ZlM1OfpvfIuYB3&9*fEqH?#E3iH3zz+~4(100Sm-$hV3iS@osDsD;9t@M?gMzyRL.9gp@eGu%1OPA$+y~;aC~g2[1OUSTD;ke~=*dM9/=v:sgrab%]D3=/Ef=R3OyRIU7DWgEA;!dv%#/8]0pbxrgI)6005;Iem::XSf/Hk?UV##&4-AJxkUXH2308s;EDa=y]6[4TAuqr_V1dBs002O%02C@A1PXSDm4kjjeqam%f)c,_,Z$.J0;9u&NkA2gfw6hOu(F3Kur,H+18$grF99nt1.99zRUNkR]Od:(4+3=&0OYtJhWUb1N6m%#3:IL~!dQnGtN[x@m*6,9d4O^*BX,eLcmQAmUIhmbgrO4xa9&iuB0Vt#]pf@$Kn510tu$^Q4OhS!%mYnZ0YC-e&^@eE4=y^CzVw?[2n7v=iO;7nkYfXY@.&#u&)9v54u/8Qf$$YbeSuw^-3px8gac*+n1CPw00-q+U.w@i[2SG$Q;Ld21@9=Q2nAFOBCZUC&KMcM0Y!,eh%5$rrUMR^NWe6W%8Vt-!0ja$K)yiGhho^f!,$st5CDJ(f,fM08@fu^!o$RbP,dg14E[@wb_/zy3=L~PhG=i~An.CS4ZLa-1?9tTBuNw,4F#3@7gPd0d3Ypbo5aWe6e4X5ut^?@3./gJF(uFzwPG6omREt_lpORlLI4m5ft18~5&-CzO%4FgAQ_bz05CuZkpKXKlG?J6/:AhV0e/7m:;aIV^3Jte$O-AL22u;#r8E!(4fQ+pAPT)tyZ/=.i~$B~/KtC3=OWt3@pk+F0jLTd[G4/[fM_JW-iygUHV:/UU%qrfTn8Q(]D@i)Oy4=tfTWAWC*_*0H^3lX2mpYSl#9g_2+9i_fG^0t^DjA?K5!^[-p(fOV4;w_lrZK=XhAd^f=#z^a^qWsfKx!^,#dWl88AoQ#0UU*]YJ)Ev-%%Wd,DI?[^k*7PzU?h5L22_0MF20fx.u;U-.DjpMWR?fCPxo78pQ4%@t1s8;hy!X0R7=AOpnw01*LL39A5Q17pPk8N3,-i9!tv7pHvRjK6tafH/$,)OB.ezmJ($ZG?$#s3yAg[9MC!NQjZiqwiOM4i?;3(zN]K3=#T!UJ]11;~xHRD*MISo^JsB+S^SJFIj%~L-m%ce35r$-pFm)d+!~BHwVJ,Oo9V^y[Kw@b9~wFz[(1EpgN~~RvF3;[w5&q[$]Sj4x@N[RRuRFhJjbhs96@&l!VOS.QAy)&3liWee2^c=~=CLymu~w0+wt4=_M^2?7vizBqfCdIFDFX%Y:zG9(/dTi7?1f[p1$1*og7p/ro%?%Kr6BA($(wB7fXmZU+&O2YR):#$C(]St?2Tg:EoN619WGC~GaQ=jg@c!7b$#1lfLUQ!Lwq1Ir;:BX[@OF~1Ny*1H0R0E~&hL^@t^gn%BvGz:4rD,=0bBE9FlB1VD%!TgCB4NNgVslhArgc#2N0f#?e2c[u0CLn100m4(_Iu8&BfrLhYs#*ta0Ki312;SXHDIb++I6d@U4Ic=R=Be;mcmrg/9/i~qcqzHUl-jZ*$X5k)]-zB,2xuNjkhnuHtv)ng0nz1&-:kXB0N=*tBp8G/fl:G_7YX&koF9C^zQ2GfzbW&?/J^ni!q^YIsda)t:jUxt7c$bkkN.f9vj5y01FHI;*N+8GtigWQPo4$!B[gjec2G-0UencH(Y^kBJ6Fv5oETQ1:)(Qmuv53+[Ko.qOLOBEI1Sh2dD2K79*D@gTFHl~Yyt26],HmSI]=z!ciud^/cz$xes%%N$1n(43.O,$;dMVhs,PcvQJ_PEtIiNe]s&(3lV2ZsSS)kur64*_H~F=Ne+iA@1Hb;g03a9R*aILqKtxXQq6DxGs5e9T1CM=(7z_*!Mgy.L3f4&hx;^K@,&@IET&96*S;kmQlL6.jv1;SI:(5XCr@/zHXdRw-oxxe:mwjXBvF:99Bs:AuwD+n2jP/x=%m/=oZoUN$1uz]T6C4I*ub1cW*5I~B41MYydfV2:9rvH1yZOet1sF#eSP#_e0;D-NKe@AR3!DybYIn;SQT?S,K78C3fLveJE;;=g7(O^GRY*;^t](pX1,G1::re*P3UEGcPg8b0(8&O1SRV@LGXc&A)EfX9aKKzIAqB*Jpm=*L8wFq-l0O!%WL#(pS;VAHOIIH_Z2wh2[6ye1Uf.X.Adw0Y5(oj2ECK2$K1$k%,3Nm7)to?px6jym95g%6S~CrBc/gCWTfo/],ky)WP1%Gelb]zUh$&9UV^iY,Kor0vzNw#]0wjuRs0(aN%/*JX&;t0S8CyQKL_O40K7RmFTEv9n5c*$XCr&H!=(zm4Str(u#e!-_?]fJ2y]H$z?Hc7G(bx*SJZP~gc;P*=GYu!7zd!H&zR;8(f*J*f]/f#38xT1CRd!_F0Ti44fEuB/ZAJyOj##6x,?qg3[wJxyGG#zKFU^hJ0&0MG-^mA=&I^K3q2QWGv:FyfeqbIV8YRCXB=hZ81IWfW[8xnV&7k*Pe1Haod^l@i2T_n=M^s[]0386F5w^]-X?WA7-7_+tf*%0=Fup-^SqmG~$O/9dtp,RTM@:M@03ceZ0RRht5Xmbb52O%Mnej~EGlqbU#1UtY8q4^!UZx,*KYT#U,-^ZX2l64R10ezwXC&Sm.O^?aY(r8941_&v]r!M6,T_Xlp_YnUkC*Y?VZp_TM[#9v$,r~J!!y2g2_&IWL?e%w)pI*dfR9n~A;uie5Ml;!2m,[LKrjFZ%AA(C5Gp:BRUtOuwFKIJm;QuMe1meDp*0Db;J)4;vsYdLKsXPOg:!J301&]03#BK,p:k%Clwv#Id]US^Z($%b&#n9/k9xrQKpn*m^KH:T0)RjD#0UR+87:8se^^s:iFXd)H;RVq,nfO(%xLR_q3XaW-ClEVh35ZNp-zBcJ5a1H]ptW*G652wUBm-v8/#Ra*cA]3es5n_)%$lQ%/)TZyr;EU75l+pg5i0D8#&D#$O3=h0oNbvlgy8m=rT$RaR1W*Bl7=J[@ySb=cBe*lRyZ42%l5@:u7;IA?;Sb1OUmv3~mw%dGdrMDLeO^$UT4!7(fIA*$9W2f!hEqaRz@hL-?rs=b7oO[VeRVAc@qnL)Z[l6Y:C1pOGuWdi7wi]fpz(8loQ[lKu^-@PjJ37Bc@+av,x%Hk3EO5[kSq]SYk-fE3!!7Q-mllgn$31uug[c4H)ef)5KMga.?m0eO)reAR[7@(1f(ZbY[jhR[*Lcj:@Stpc$ai.BPlk1:qWz)l4CI)5t~4jF(bwWuS+fC0g.uT2Jz@QPfW03.kI%K&&KU-]@Ajxd5@K?*ve!2fs]1A,;73($ReJNdqLD!KCD1V7YX!hi3*w~RsL0KraRk?nRW90J+_An?x42g8eqfqqCv03VNE1g:Ml!BE]8bJ#^&4=3$-p7hclAPQ-6aE1WJ[2^6glu7gjfLw_TfE5c5(g5%#((CU=J?6s30eAqK0)!0#Y=h=vhJdO8!Yf-V2N;q033xEX]sI;(fE-QI8Ugqg5WmPkE3@4l.?Y5M5.=!0Hw9^Jz]%[0i~$0858y*60Xvi6/C5D]2MDK?3*bR$lLit2=(SY+BkCFeh/v@d3Jv&(?Z^ZBCZGxm5yRv!STP@4&JflVh6bJ@3:WJA=BX/H0xYV2mVW[]4[=s#Bqlt5mi~icx(E!21+!KlGg!jOIIwk)K_ZG^9l!;gOCWv(5]LjkkE];(Vf/772XFw4/zvy8p$s]I;;z#C&!m+.c_xVwfB.s[#(;_n56_Y:0mvZ^#jW6Y009Vq7BHQd&H$gH%=vY=P*2IH5DqZ@0uYEB.Kfx?QltSz04j!jMoa(;Xv4sM5(8*HVEJY)5FNk+0R1Ax5s(-=5P_$1iHtxL71])jpS.jxJ^KPtiSQGvG!/lILewj##9hDi==yc0]9/G3DnQ4^1JHmN?,~~N0#;s3.jxEP)36~SLH^$wD0^Qpb?zue^F&pw2ECW%$REDg0Ra_rcpt=p*7xOY@!K?HK[#H9?$iIS=o*jvACWCS8vF]&I3z241B6qXiJ8AH(E0C#Pgr[](15rmo&ohraU0[r!Hki:RwuxBn&bKc]RyFj/MfAv=%47w)_72Ii+7cS7s;s$0Il.@e2xA12S6;c-]cKz6mBt3evUu/5GYH7Qu#gskOfEJY7T$DBn^QaPKma_,~2-Dcw7Gu][3d]!$imfg@,_$,+%sq,)sXzz-D-=hKYrx0J2OkvM0od*=wUaU.nt1B!w0rfL@Bu0&E0YON:Y-GZrxfA?S5s79d~zrGfrLOaz3F9asl%t1w4ofV9E!3.L-^ul,1h%7IVfgpgMNOF/R4AOi,3-?d;uJ??.#GC-5AUj~1JK#;F0A3=.*,1rL154r$b315gS3[p.;A,9SC-sGKALjfp5s9Ewo1?ADGjlcl@-6Mb=z-uA(8zR^,t#NPQP2Q@!kQ6F#&e8Ie2MWj-=vaiIbD)s^m.6es0bi7GfD8ly3.u.Rg~hZ2J%k&-=3RA7$u[1?UGSMtAA_qlpOvS[zQR,6bQ4v2:Xw)%4?y./w+R~OYVgje?%mE]%a^r)(;Nd+-k[5W6V])FGD2Iv-C2c/YhfZ6$I6ev@le.sDNtHzM^KYnECS)MA9BC%*NWHWhY*.Ag+844ZIDnDmLuc6[5?/@xXf)T/;8&-W,bR%=sv]-gR%z[0#FwN126SkFp!W4yaC_Khdg/i-+hExl4/dp;Ge1R=[7^kssG.y[KTRL35o-s7L7lfHVLO7pebw*xqV:1o@wfE0[Zng@51,)KnjvR:Vd:h&/p_O3NW7nfl,k7e)tcRzQ5laz#bRs=c/Tu3;vjACHo0DhieQn2w)wJ0)b7Spg+M7@&S,L2mnxoi!b#Px=nGJ:w]cCV2inoT(Q7jHKBSDguc$af.B.O3ttZlz~6m3h6rjUife$GVL()I#tp:)8UQFMMwSQ#rHFhCIOZ2%0&.!bU?W3d26$n?lmU1&03BdmKoG/sFflR?27$jb1@Xoz0Y[!gUz*hfH][aUl/%gay]&*i.)@oP1C~Ytf!UHq8Ds,t!0[QHkOT]@-bNfQIsuF$(l?fFfWE]90$BxC045g(:2Mf0*0ez&3/nn=-r:7jUuVwJkpMsncSt5&Ps-nk1@%m@3@b/B$OHfr1T6piq5Kdn3(Wyao(ez?^GXTPo.5QT[2f&YXTuGT8^Vrg0_jhDP5lrTTYTNS-8)fO-.Lg/]MG=hcqioQwPA8]0F#:aM~z.*mPklj6$5OK]]LK=)NT,3:2O#VHUcMSYjBV,M(X&FT$98r042hF-R_jo^5[W9l),ek02ajc1*t!OOI(]d]@AM6=lE3&:rjHZdq?zb!szpt=%!%^ZO=88Ch.n+!8i&7HK37Y5C^(jCNKbcxcYD.1]eWjf2b=N56;TXANP,RdFM=PZ^6,wcb+vsak)djB&:g+g3_(Lg!9i#8)wS4DW]82YkyXtAPT908+p(.e-+(:0EB/b1*v?NZ~!vOZ~+oP/eM1H1)6.VaHS$=-~WKmddC5cgzO7m1Oq^=DF6XLo[VGd+!b5L0RRQb0I2~0wUg;VtJeT@Q^+F5a]1?l1!tY0:Wl[7VMt]q0bKLrXVG_I0MG(cH?y)X&X9ot17!l2);NjW:@1wU)7DE83yEUs)_Os.dgKl=!o#(3[t#Hq3ILRu0GG_H2fzVg/.9*bgbQ2#PgOV02hRa%1.id.6C1^8:)XYyUZdT&&^s,(LG=gO1,mdGJ=x9Wf^t%.RW.8Pw4N%!OwBz_y$lop&,FgR4d,YcP]I&ks~H1hDZu$pH@KKSPwIzg4rRpFC^e8-6T%(-k;^aJkRO2C0)o(H=G1[j1c(h4d@WABo_i/x3JH/!F?8-T/st8Ij$[ffEI:Q~yWb#TKu~y*e1=n.P]1R6QFzdT&jqxD)c1]mT[(45xf4(b)YV=Qd@w$1;t)p[.=s^2pg4edy;$@1&2YN-JJ.Mn+n.!6RslZR8h^R;pO#QaAQ%H^T[$Tu5CSP+7$%kVuffMfCNQ;h/K%$aK2NKgnL$:c$aElnI$#.v1!=wozaR;eJlIR0VB9A=ljR#gUzn&%XPjZNjwu2P0ly#q)9T-s01p9AAt-/I,]e1bMN]4YfQtd~2-Y__J^7M_pp._3ipQ[40^*fTe1T/_mmI51kV/dc9JetA00-m,*[E=qVxpi5m]vg203,]0kuzW(nlgi@U^E.x]9XV,C;Ny=px7*cpju%D5_*+HKo:s&-5ax^6QdwhL-=fh0AS3l/fN+408k2H0d7;JOdJ3w0pf5R@lOw/m2@Z17]u!g!T?wJQ3!?p]~@jJzz@/?K:#qofXK[W0bl;S4h]$i+&zvOq8CO+17oVc1!u~@@=7@[$IC#diL;r&1YQr%57mJDK70h*$Rpu4q#70l0Syl#A$$S90vW~#8bAgRAbc7ezyKjM3%yKG9sD(Bz#x[.HU_gW;f.9c8^]DUAO8G+Gfo44F:ZVeF_xw5f4#tR.OM^)5-#6bcn:_x-*UTHE)#zOxDH$A3/7,GFz/@$M_@9$jIZfC,GWipckjCVgXdhQR:nS-[~XjY(4K=951]e$ewZ1E8iC%_*o6Gx1OLDMK/+@.h&NzC0SAD;dZ6@_pWoGSkcH&SU!Mcl-~m2E/=s]=aJqo!Mv(jH!#.(8yxyA&AWUIC$X/cD4[O~^^K6bm*98Ud$NH+PKC.X92dimkcj]w3OV$jrdBGA0JoZ6gi,+x*FX)TWFbs%pa10O:hN3k38*~^%G-CJ=K,~2_.0[[Z5CHJ7](xKv!$#lVKLWqkyC4r5f(Chne83O=4*-gTmJEytF$%Lb5wX7_75y.ze)qecUK$2KAFqD;2mXj^F-l@6(A3b=.&YE.YyY7-m::;DwZVR/93Xxx7K_mYzn:5a&x!ac3)Ccl.RKvHJ@1-W]@v9pfW(V$uz9C3F!!d+V1R5+1j7ImoMRP20j&Shd@(d9K:?T6Fa,.(015*;/?6-spdb.iBw!eM&H#8BFU$diV;Y#99_!Io0pJP%pN:.8/6C:TAcy7vfGuGMBt8HF388_ckBMu51@%dmWf1z24J,5S/nWwWPysFTfNL,q1epkW8c=?=n=K(COr,l(3TDT[1u%gCafHKTqXMj-sNiqJ%p2hHb~p_&AS;(4hy-QFiQx@Npa+~!HFz,rkMz~(xL6)SqXZkkP[&qt?0,Dcer1Xv$pc%2@&w_@YUKLZ]DN=8p9?3D6o4%BL?-7Ayg&p2YhuoS=O+tI?Jrl@f$f,v6Acr0"⟩]⟩

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryData
end
