module

public import DiskCovering.N29.Lower.B17.K10.Zero.NineExit
public import DiskCovering.N29.Lower.B16.DeepNeighborTax
meta import DiskCovering.N29.Lower.B17.K10.Zero.NineExit
meta import DiskCovering.N29.Lower.B16.DeepNeighborTax

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (StarSet innerRows paired_star)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open B16.Classification.SixteenRingCore
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
abbrev Loss (D : PhysicalDiagram d mark r) := B16.Classification.SixteenRingCore.Four.Loss D
theorem original_block (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) : B16.Classification.SixteenBlock.Original D C.patch:=by
  have q:Q.card=12:=by rw [←C.labels.core_set,Finset.card_image_of_injective _ C.labels.core.injective];decide
  have full : Q=Finset.univ\positiveOwners d:=by
    apply Finset.eq_of_subset_of_card_le
    · intro x m;exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp A.nonowners m⟩
    · have cnt:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
      rw [Finset.card_univ,Fintype.card_fin,hb] at cnt;have h:=M.count_le;omega
  have b : 12≤Q.card ∧ Q.card≤13:=by omega
  have exterior : B16.Classification.SixteenBlock.Exterior D Q:=Or.inl full
  exact ⟨b,B16.Classification.SixteenBlock.shape C.patch b (by rw [C.size];decide) (by rw [C.size,q];decide),exterior,fun _ h=>B16.Classification.SixteenBlock.closed_stars A M exterior h⟩
theorem four (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    {x : Fin n} (deep:x∈B15.Classification.FifteenOuter.deep D Q) (deg:(neighbors D.labels.1 x).card=4) :
    Loss D (onBlock D.labels.1 Q) (133/100) ∧ Loss D (innerRows D) (179/100) ∧ Loss D D.labels.1 (179/100):=by
  let P:=C.patch;have L:=original_block C M A
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  obtain ⟨S⟩:=paired_star M A deep
  obtain ⟨J⟩:=DiskCovering.N29.Lower.Classification.FourLink.ordered D no deg
  obtain ⟨a,off⟩:=B16.Classification.SixteenRingCore.Four.nonrim P (Or.inl C.size) J
  have central:StarSet D x⊆onBlock D.labels.1 Q:=by
    intro f h;obtain ⟨valid,m⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨valid,L.incident_in A deep valid m⟩
  have one:StarSet D x ∪ ({a}:Finset (Fin 4)).image (B16.Classification.SixteenRingCore.Four.adjacentRow J S)⊆onBlock D.labels.1 Q:=by
    apply Finset.union_subset central;simpa using B16.Classification.SixteenRingCore.Four.internal_opposite P L A deep J S off
  have two: StarSet D x∪Finset.univ.image (B16.Classification.SixteenRingCore.Four.adjacentRow J S)⊆innerRows D:=by
    intro f h;apply S.inside;rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_left _ h
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have physical:innerRows D⊆D.labels.1:=by intro f m;rcases Finset.mem_union.mp m with m|m <;> exact (Finset.mem_filter.mp m).1
  have budget (p : Finset (Fin 4)) (F : FaceSet n) (actual:F⊆D.labels.1)
      (sub:StarSet D x∪p.image (B16.Classification.SixteenRingCore.Four.adjacentRow J S)⊆F) (t : ℝ)
      (paid:t≤4*(faceCap:ℝ)-4+p.card*((faceCap:ℝ)-2301/2000)):Loss D F t:=by
    intro T pos;apply (B16.Classification.SixteenRingCore.Four.original_subset S M T pos no deg J p F actual sub).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [paid]) (sq_nonneg r)
  exact ⟨budget {a} _ (Finset.filter_subset _ _) one _ (by norm_num [faceCap]),
    budget Finset.univ _ physical two _ (by norm_num [faceCap]),
    budget Finset.univ _ (Finset.Subset.refl _) (two.trans physical) _ (by norm_num [faceCap])⟩
theorem five_core (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    {x : Fin n} (deep:x∈B15.Classification.FifteenOuter.deep D Q) (deg:(neighbors D.labels.1 x).card=5) :
    Loss D (onBlock D.labels.1 Q) (27/100):=by
  intro T pos;apply DiskCovering.N29.Lower.Classification.SmallStar.contained M T pos x (Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1) deg.le _ (Finset.filter_subset _ _)
  intro f h;obtain ⟨valid,m⟩:=Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨valid,(original_block C M A).incident_in A deep valid m⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (StarSet innerRows paired_star)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cover_radius_pos onBlock)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open B16.Classification.SixteenRingCore B16.Classification.FiveLink DiskCovering.N29.Lower.Classification.FiveLink DiskCovering.N29.Lower.Classification.FivePrice
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
theorem five_paired (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) {x : Fin n}
    (deep:x∈B15.Classification.FifteenOuter.deep D Q) (deg:(neighbors D.labels.1 x).card=5) :
    Loss D (innerRows D) (333/1000) ∧ Loss D D.labels.1 (333/1000):=by
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  obtain ⟨S⟩:=paired_star M A deep;obtain ⟨J⟩:=DiskCovering.N29.Lower.Classification.FiveLink.ordered D no deg
  let e:=fun a:Fin 5=>S.opposite (B16.Classification.SixteenRingCore.Five.face (D:=D) J a)
  have sub (a : Fin 5):e a∈innerRows D:=S.inside (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have star:StarSet D x⊆innerRows D:=Finset.subset_union_left.trans S.inside
  have actual:innerRows D⊆D.labels.1:=by intro f m;rcases Finset.mem_union.mp m with m|m <;> exact (Finset.mem_filter.mp m).1
  have B:onBlock D.labels.1 Finset.univ=D.labels.1:=by simp [onBlock]
  have op (a : Fin 5) : Opposite (Q:=Finset.univ) J a (e a):=
    ⟨Finset.mem_filter.mpr ⟨S.actual _,Finset.subset_univ _⟩,B16.Classification.SixteenRingCore.Five.opposite S J a,S.outside _⟩
  let G:Patch D Finset.univ x:=⟨J,0,1,by decide,e 0,e 1,op 0,op 1,
    different_opposites J (by decide : (0:Fin 5)≠1) (op 0) (op 1),fun i=>B.symm ▸ J.face i⟩
  have big:7≤D.labels.1.card:=by have h:=Finset.card_le_card (S.inside.trans actual);rw [S.card_union,deg] at h;omega
  refine ⟨?_,B16.Classification.SixteenRingCore.Five.full M A deep deg big⟩;intro T pos
  let F:=innerRows D;let v:=DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ T d
  let a:=fun g=>if g∈F then v g else (faceCap:ℝ)
  let k:=D.labels.1.card-7
  have count : (onBlock D.labels.1 Finset.univ).card=k+7:=by rw [B];dsimp only [k];omega
  have rp:=cover_radius_pos M.covering;have sp:=inv_pos.mpr rp;have unit:r⁻¹*r≤1:=by simp [rp.ne']
  have inside (i : Fin 5) : starFace J i∈F:=star (B16.Classification.SixteenRingCore.Five.face (D:=D) J i).property
  have cap (g) (m : g∈onBlock D.labels.1 Finset.univ):a g≤faceCap:=by
    by_cases m:g∈F
    · simp only [a,ite_eq_left m];exact DiskCovering.N29.Lower.Classification.OriginalScaled.cap sp unit M T (actual m)
    · simp [a,m]
  have h:=seven_pay G count a (fun g=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g x) (faceCap:ℝ) cap
    (fun i => by
      change a (starFace J i)+_≤_
      rw [show a (starFace J i)=v (starFace J i) from ite_eq_left (inside i)]
      exact DiskCovering.N29.Lower.Classification.OriginalScaled.at_vertex sp unit M T pos (J.face i) (Finset.mem_insert_self _ _))
    (by
      change a (starFace J 0)+a (e 0)+_≤_
      rw [show a (starFace J 0)=v (starFace J 0) from ite_eq_left (inside 0),
        show a (e 0)=v (e 0) from ite_eq_left (sub 0)]
      exact DiskCovering.N29.Lower.Classification.OriginalScaled.across sp unit M T pos J 0 (op 0))
    (by
      change a (starFace J 1)+a (e 1)+_≤_
      rw [show a (starFace J 1)=v (starFace J 1) from ite_eq_left (inside 1),
        show a (e 1)=v (e 1) from ite_eq_left (sub 1)]
      exact DiskCovering.N29.Lower.Classification.OriginalScaled.across sp unit M T pos J 1 (op 1))
    (by rw [B];exact (original_degree D no).2.trans deg) (by rw [B];exact DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x no)
  have all: (∑ f∈D.labels.1,a f)≤(D.labels.1.card:ℝ)*(faceCap:ℝ)-333/1000:=by
    rw [B] at count h
    rw [count,Nat.cast_add,Nat.cast_ofNat];norm_num [rate,single,pair,faceCap] at h ⊢
    linarith only [h,Real.pi_gt_d6]
  have equal: (∑ f∈D.labels.1,a f)=(F.card:ℝ)*0+((D.labels.1.card:ℝ)-F.card)*(faceCap:ℝ)+(∑ f∈F,v f):=by
    have eq:=(Finset.sum_sdiff (f:=a) actual).symm
    rw [eq]
    have out : (∑ f∈D.labels.1\F,a f)=(D.labels.1\F).card*(faceCap:ℝ):=by
      calc
        _=∑ _f∈D.labels.1\F,(faceCap:ℝ):=Finset.sum_congr rfl (fun f m=>ite_eq_right (Finset.mem_sdiff.mp m).2)
        _=_:=by simp
    rw [out,Finset.card_sdiff_of_subset actual,Nat.cast_sub (Finset.card_le_card actual)]
    have insideSum : (∑ f∈F,a f)=∑ f∈F,v f:=Finset.sum_congr rfl (fun f m=>ite_eq_left m)
    rw [insideSum];ring
  rw [equal] at all
  change _+_+(∑ f∈F,r⁻¹^2*DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f)≤_ at all
  rw [←Finset.mul_sum,inv_pow] at all
  have p:(r^2)⁻¹*(∑ f∈F,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f)≤(F.card:ℝ)*(faceCap:ℝ)-333/1000:=by nlinarith only [all]
  have res:=mul_le_mul_of_nonneg_right p (sq_nonneg r)
  rwa [mul_comm ((r^2)⁻¹) _,mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 rp.ne'),mul_one] at res
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars
def sourceOrdinals : Array Nat := #[390,1097,1173,1554,1555,1565,1902,1903,1914,1915,1997,2017,2034,2074,2099,2178,2229,2241,2253,2343,2348,2355,2363,2379,2389,2396,2420,2425,2439,2454,2463,2475,2499,2681,2710,2736,2904,2914,2916,2961,2976,3010,3022,3034,3048,3112,3204,3208,3384,3626,3773,3830,3864,3926,4198,4221,4259,4335,4353,4359,4371,4377,4420,4422,4432,4437,4461,4462,4467,4503,4509,4515,4527,4528,4530,4538,4539,4544,4545,4546,4547,4551,4552,4554,4557,4558,4563,4564,4566,4568,4574,4576,4577,4580,4581,4582,4585,4590,4592,4593,4598,4600,4602,4604,4605,4606,4607,4611,4612,4614,4619,4623,4624,4626,4628,4629,4635,4636,4640,4643,4646,4647,4648,4650,4706,4734,4735,4739,4742,4746,4747,4749,4751,4753,4754,4760,4761,4763,4770,4771,4774,4775,4777,4780,4782,4783,4798,4806,4808,4810,4812,4815,4824,4834,4837,4838,4840,4847,4852,4856,4857,4864,4871,4872,4875,4878,4879,4881,4882,4890,4903,4904,4907,4910,4914,4916,4919,4920,4922,4923,4943,4948,4955,4958,4962,4966,4969,4970,4972,4974,4975,4979,4980,4981,4989,4991,4995,4999,5001,5004,5008,5009,5010,5012,5013,5014,5016,5017,5018,5020,5021,5022,5024,5025,5026,5027,5029,5034,5035,5037,5038,5041,5044,5045,5047,5048,5049,5051,5053,5056,5059,5060,5063,5066,5067,5069,5072,5073,5074,5076,5077,5078,5080,5081,5084,5085,5086,5088,5089,5091,5092,5093,5094,5095,5108,5115,5116,5117,5118,5119,5121,5124,5125,5127,5128,5133,5135,5138,5140,5142,5144,5146,5149,5150,5151,5154,5155,5158,5162,5164,5166,5167,5168,5169,5172,5175,5176,5178,5180,5182,5184,5187,5189,5192,5193,5196,5199,5203,5204,5205,5206,5207,5208,5210,5211,5212,5214,5215,5216,5218,5219,5220,5221,5222,5226,5227,5228,5229,5231,5233,5236,5237,5238,5241,5243,5246,5252,5253,5254,5255,5257,5258,5259,5260,5268,5269,5270,5271,5272,5273,5274,5276,5277,5278,5279,5280,5281,5282,5284,5285,5286,5287,5288,5289,5290,5291,5293,5294,5295,5296,5297,5298,5299,5300,5303,5304,5306,5307,5309,5310,5311,5312,5313,5314,5315,5316,5317,5319,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5332,5333,5334,5335,5336,5337,5338,5346,5347,5348,5349,5350,5351,5352,5353,5354,5355,5356,5357,5362,5363,5365,5368,5369,5370,5371,5372,5373,5374,5375,5376,5378,5379,5380,5381,5382,5395,5398,5399,5401,5404,5405,5406,5408,5411,5412,5414,5417,5418,5419,5420,5421,5422,5423,5424,5426,5428,5429,5430,5432,5435,5436,5438,5441,5442,5443,5444,5445,5446,5448,5449,5450,5451,5452,5453,5454,5455,5456,5457,5458,5459,5460,5461,5462,5463,5464,5466,5467,5469,5472,5473,5474,5475,5477,5478,5479,5480,5481,5482,5484,5485,5486,5487,5488,5491,5493,5494,5521,5522,5524,5529,5531,5533,5535,5536,5538,5539,5540,5542,5544,5545,5546,5547,5549,5552,5559,5562,5568,5579,5583,5584,5585,5586,5588,5589,5591,5592,5595,5598,5600,5604,5605,5618,5621,5625,5626,5628,5629,5633,5637,5641,5642,5644,5645,5646,5648,5650,5652,5656,5657,5658,5660,5661,5666,5668,5673,5676,5677,5679,5680,5683,5686,5687,5691,5693,5694,5696,5697,5700,5704,5707,5711,5712,5714,5716,5718,5722,5724,5727,5728,5729,5730,5733,5735,5736,5738,5740,5742,5744,5745,5750,5754,5756,5787,5790,5791,5795,5796,5803,5809,5810,5812,5817,5820,5821,5822,5827,5830,5831,5832,5834,5835,5837,5839,5840,5841,5842,5843,5844,5845,5846,5848,5849,5850,5853,5854,5855,5857,5858,5866,5868,5869,5870,5872,5877,5878,5881,5882,5886,5889,5891,5892,5896,5900,5903,5904,5910,5915,5916,5919,5920,5921,5923,5928,5931,5932,5934,5937,5938,5939,5942,5943,5947,5953,5957,5962,5967,5968,5970,5971,5972,5978,5980,5982,5983,5990,5992,5993,5994,5995,5998,5999,6000,6002,6003,6004,6005,6007,6008,6009,6016,6018,6019,6020,6021,6023,6025,6026,6028,6029,6030,6032,6034,6037,6041,6047,6052,6055,6056,6057,6060,6062,6065,6068,6074,6076,6079,6083,6084,6085,6087,6092,6094,6097,6100,6106,6109,6110,6111,6113,6114,6118,6119,6120,6121,6124,6125,6126,6128,6130,6131,6132,6133,6135,6137,6145,6147,6148,6151,6158,6160,6161,6162,6164,6166,6167,6172,6176,6177,6179,6180,6181,6189]
def outerTariff : Array Nat := #[0,1790,333,0]
def centralTariff : Array Nat := #[0,1330,270,0]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim onBlock positiveOwners tripleArea)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix B16.Classification.SixteenRingCore
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem shell_sum (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose)
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤∑ f∈onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f:=by
  let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers (backwards C.cumulative.flip p) d
  let v:=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose;let x:=fun i : Fin 12=>e (v i)
  let F:=Central.Classification.SeventeenCentral.Network.central C.labels C.key C.pose
  obtain ⟨_,_,_,site,_⟩:=loc
  have pts (j : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Shell) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j=(x∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old C.pose p) j:=by
    rw [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,site,show Central.Classification.SeventeenCentral.Annular.sh j=Central.Classification.SeventeenCentral.Annular.inner (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j) from rfl,center_at_pose]
    change e (C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute p (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)))=e (C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old C.pose p j))))
    rw [(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.transport C.pose p j).1]
  have one (f : Fin 12) : |twice (x (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 0)) (x (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 1)) (x (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 2))|=2*DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (F f):=by
    let a:=v (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 0);let j:=v (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 1);let k:=v (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 2)
    have mem:F f∈onBlock D.labels.1 Q:=Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees ▸ Finset.mem_image_of_mem _ (Finset.mem_univ f)
    have valid: F f∈D.labels.1:=(Finset.mem_filter.mp mem).1
    have eq:({a,j,k}:Finset (Fin n))=F f:=by
      simpa only [a,j,k,v,F,Central.Classification.SeventeenCentral.Network.central,Finset.map_insert,Finset.map_singleton] using congrArg (Finset.map v) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.table.2.1 C.key f)
    have h:=area_three T pos (eq.symm ▸ valid);rw [eq,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.unit_area T valid] at h
    have abs0:|twice (e a) (e j) (e k)|=|orient (d a) (d j) (d k)|:=by
      cases turn : backwards C.cumulative.flip p with
      | false =>
        simp only [e, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers, turn, Bool.false_eq_true, ite_false]
        congr 1
        dsimp [twice,orient,vsub,cross]
        ring
      | true =>
        simp only [e, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers, turn, ite_true]
        rw [show twice (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites d a) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites d j) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites d k)=
          -orient (d a) (d j) (d k) by
            dsimp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites,Geometry.Basic.OrthogonalPhase.reflect,twice,orient,vsub,cross]
            ring, abs_neg]
    change |twice (e a) (e j) (e k)|=_
    rw [abs0];change _=|orient (DiskCovering.N29.Lower.Classification.OriginalArea.p d a) (DiskCovering.N29.Lower.Classification.OriginalArea.p d j) (DiskCovering.N29.Lower.Classification.OriginalArea.p d k)|/2 at h
    simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled_orient,abs_mul,abs_of_nonneg (sq_nonneg (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ))] at h
    norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] at h;linarith only [h]
  have sum:=Finset.abs_sum_le_sum_abs (fun f : Fin 12=>twice (x (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 0)) (x (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 1)) (x (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f 2))) Finset.univ
  rw [←DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.core_stokes] at sum;simp_rw [one] at sum
  rw [←Finset.mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at sum
  rw [funext pts,show x∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old C.pose p=(x∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex)∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old C.pose p from rfl,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.reverse_area,
    ←Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees,Finset.sum_image (Central.Classification.SeventeenCentral.Network.central_injective _ _ _).injOn]
  split <;> linarith only [sum,le_abs_self (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (x∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex)),neg_le_abs (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (x∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex))]

def bandTax (c : Fin 471) : ℚ:=if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=4 then 179/100 else if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=5 then 333/1000 else 0
def centerTax (c : Fin 471) : ℚ:=if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=4 then 133/100 else if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=5 then 27/100 else 0
structure Costs {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (c : Fin 471) : Prop where
  boundary : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U)≤(39*(faceCap:ℝ)-(bandTax c:ℝ))*r^2
  central : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(12*(faceCap:ℝ)-(centerTax c:ℝ))*r^2
  inside : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U≤(22*(faceCap:ℝ)-(bandTax c:ℝ))*r^2
  whole_lower : (51/2:ℝ)<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def first (c : Fin 471):Fin 12:=if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree c 10≤DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree c 11 then 10 else 11
def second (c : Fin 471):Fin 12:=if first c=10 then 11 else 10
def linked (c : Fin 471):Bool:=decide (∃ f∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model c,10∈f ∧ 11∈f)
theorem degrees : (∀ c : Fin 471,10≤(first c).val ∧ 10≤(second c).val ∧ first c≠second c ∧
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree c (first c) ∧ (linked c=true→∃ f∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model c,first c∈f ∧ second c∈f) ∧
    (linked c=false → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=4)) ∧
    ((List.finRange 471).filter (fun c=>decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high c≤8) && !linked c)).length=29:=by native_decide
def sharpCentral (c : Fin 471):ℚ:=if linked c then (if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=4 then 149/100 else if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=5 then 333/1000 else 0) else centerTax c
theorem edge (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (eq:linked C.key=true) :
    Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose (second C.key)∈neighbors D.labels.1 (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose (first C.key)):=by
  let v:=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose;let c:=C.key
  have w:=degrees.1 c
  obtain ⟨f,hf,wf,wg⟩:=w.2.2.2.2.1 eq
  have trueFace : f.map v∈onBlock D.labels.1 Q:=Central.Classification.SeventeenCentral.Catalog.transport C.labels c C.pose C.agrees ▸ Finset.mem_image_of_mem _ hf
  exact adjacent_of_face (Finset.mem_filter.mp trueFace).1 (v.injective.ne w.2.2.1)
    (Finset.mem_map.mpr ⟨_,wf,rfl⟩) (Finset.mem_map.mpr ⟨_,wg,rfl⟩)
theorem reduced (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (deep:Inner D Q) : Loss D (onBlock D.labels.1 Q) (sharpCentral C.key:ℝ) ∧
      Loss D (innerRows D) (bandTax C.key:ℝ) ∧ Loss D D.labels.1 (bandTax C.key:ℝ):=by
  let c:=C.key
  obtain ⟨lo,hi,xy,key,_,unlinked⟩:=degrees.1 c
  have pair:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C deep (first c) lo
  have other:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C deep (second c) hi
  have dx:=key.trans pair.2;let B:=original_block C M A
  have big : 7≤(onBlock D.labels.1 Q).card:=by
    rw [←Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees,Finset.card_image_of_injective _ (Central.Classification.SeventeenCentral.Network.central_injective _ _ _)];decide
  by_cases fourDeg:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=4
  · obtain ⟨central,inner,all⟩:=four C M A pair.1 (dx.symm.trans fourDeg)
    refine ⟨?_,by simpa [bandTax,c,fourDeg] using inner,by simpa [bandTax,c,fourDeg] using all⟩
    by_cases linked0:linked c=true
    · have b:=B16.Classification.SixteenRingCore.Four.central C.patch B M A pair.1 (dx.symm.trans fourDeg) other.1 (edge C linked0)
      simpa [sharpCentral,c,linked0,fourDeg] using b
    · simpa [sharpCentral,centerTax,c,linked0,fourDeg] using central
  by_cases fiveDeg:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=5
  · obtain ⟨inner,all⟩:=five_paired M A pair.1 (dx.symm.trans fiveDeg)
    have linked0:linked c=true:=by by_contra! h;have q:=unlinked (Bool.eq_false_of_not_eq_true h);omega
    have b:=B16.Classification.SixteenRingCore.Five.central C.patch B M A pair.1 (dx.symm.trans fiveDeg) big other.1 (edge C linked0)
    exact ⟨by simpa [sharpCentral,c,linked0,fourDeg,fiveDeg] using b,by simpa [bandTax,c,fourDeg,fiveDeg] using inner,
      by simpa [bandTax,c,fourDeg,fiveDeg] using all⟩
  have full (F : FaceSet n) (sub:F⊆D.labels.1) : Loss D F 0:=by
    intro T _;have h:=Finset.sum_le_sum (s:=F) (fun f m=>raw_cap T M.covering (sub m))
    simp only [sub_zero];simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using h
  have all:innerRows D⊆D.labels.1:=by intro f m;rcases Finset.mem_union.mp m with m|m <;> exact (Finset.mem_filter.mp m).1
  have z:sharpCentral c=0:=by unfold sharpCentral;split <;> simp [centerTax,fourDeg,fiveDeg]
  exact ⟨by simpa only [c,z,Rat.cast_zero] using full (onBlock D.labels.1 Q) (Finset.filter_subset _ _),
    by simpa [bandTax,c,fourDeg,fiveDeg] using full _ all,by simpa [bandTax,c,fourDeg,fiveDeg] using full _ (Finset.Subset.refl _)⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars
