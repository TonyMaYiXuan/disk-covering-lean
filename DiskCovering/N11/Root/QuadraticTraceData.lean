module

public import DiskCovering.N11.Root.QuadraticTraceCore
public import DiskCovering.N11.Root.QuadraticTraceData.Block000
public import DiskCovering.N11.Root.QuadraticTraceData.Block001
public import DiskCovering.N11.Root.QuadraticTraceData.Block002
public import DiskCovering.N11.Root.QuadraticTraceData.Block003
public import DiskCovering.N11.Root.QuadraticTraceData.Block004
public import DiskCovering.N11.Root.QuadraticTraceData.Block005
public import DiskCovering.N11.Root.QuadraticTraceData.Block006

@[expose] public section

/-! Generated from the canonical compressed quadratic norm trace and its
three source polynomials.  This module contains input literals only; the
actual acceptance theorem is proved separately in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Root.RootQuadraticTrace11
open QuadraticTraceData.RootQuadraticTrace11 (p000 p001 p002 p003 p004 p005 p006 p007 p008 p009 p010 p011 p012 p013 p014 p015 p016 p017 p018 p019 p020 p021 p022 p023 p024 p025 p026 p027 p028 p029 p030 p031 p032 p033 p034 p035 p036 p037 p038 p039 p040 p041 p042 p043 p044 p045 p046 p047 p048 p049 p050 p051 p052 p053 p054 p055 p056 p057 p058 p059 p060 p061 p062 p063 p064 p065 p066 p067 p068 p069 p070 p071 p072 p073 p074 p075 p076 p077 p078 p079 p080 p081 p082 p083 p084 p085 p086 p087 p088 p089 p090 p091 p092 p093 p094 p095 p096 p097 p098 p099 p100 p101 p102 p103 p104 p105 p106 p107 p108 p109 p110 p111 p112 p113 p114 p115 p116 p117 p118 p119 p120 p121 p122 p123 p124 p125 p126 p127 p128 p129 p130 p131 p132 p133 p134 p135 p136 p137 p138)

def canonicalTraceSHA256 : String := "a49e346d25148ba9e20dc65f3c37f9b5445e42c8fb354f511b7a67ca844db7ee"
def sourceFamilySHA256 : String := "5c3b6b9204f5c3ca36cd5707d885feb2a2540af92687271ac5e639d6344c469e"
def sourceExtra6SHA256 : String := "a58d48058af01215892d6bccf34c048ecf768686d8f4f44edd0db43782128c6e"
def sourceExtra22SHA256 : String := "b12327887791a0563db79d0d01b282b7fd844adbecae6f8f3eab84f2c3ea0645"

def traceY : Poly := p000
def traceW : Poly := p001
def normFamilySource : Poly := p136
def normExtra6 : Poly := p137
def normExtra22 : Poly := p138

def actualRows : List Row := [
  ⟨.atom,[],⟨p002,p003,p002⟩,p002,some ⟨p002,p003,p002⟩⟩,
  ⟨.atom,[],⟨p004,p003,p002⟩,p002,some ⟨p004,p003,p002⟩⟩,
  ⟨.atom,[],⟨p005,p003,p002⟩,p002,some ⟨p005,p003,p002⟩⟩,
  ⟨.atom,[],⟨p006,p003,p002⟩,p002,some ⟨p006,p003,p002⟩⟩,
  ⟨.atom,[],⟨p000,p003,p002⟩,p002,some ⟨p000,p003,p002⟩⟩,
  ⟨.atom,[],⟨p007,p003,p002⟩,p002,some ⟨p007,p003,p002⟩⟩,
  ⟨.atom,[],⟨p008,p003,p009⟩,p002,some ⟨p008,p003,p009⟩⟩,
  ⟨.atom,[],⟨p003,p010,p011⟩,p010,some ⟨p003,p002,p012⟩⟩,
  ⟨.neg,[0],⟨p010,p003,p002⟩,p002,none⟩,
  ⟨.neg,[5],⟨p013,p003,p002⟩,p002,none⟩,
  ⟨.add,[6,9],⟨p014,p003,p009⟩,p002,none⟩,
  ⟨.neg,[8],⟨p002,p003,p002⟩,p002,none⟩,
  ⟨.add,[7,11],⟨p011,p010,p011⟩,p002,none⟩,
  ⟨.neg,[5],⟨p013,p003,p002⟩,p002,none⟩,
  ⟨.add,[6,13],⟨p014,p003,p009⟩,p002,none⟩,
  ⟨.neg,[8],⟨p002,p003,p002⟩,p002,none⟩,
  ⟨.add,[7,15],⟨p011,p010,p011⟩,p002,none⟩,
  ⟨.add,[3,0],⟨p015,p003,p002⟩,p002,none⟩,
  ⟨.mul,[6,5],⟨p016,p003,p009⟩,p002,none⟩,
  ⟨.mul,[7,8],⟨p003,p002,p011⟩,p002,none⟩,
  ⟨.mul,[4,19],⟨p003,p010,p009⟩,p017,none⟩,
  ⟨.add,[18,20],⟨p016,p010,p009⟩,p009,none⟩,
  ⟨.mul,[1,21],⟨p016,p010,p018⟩,p004,none⟩,
  ⟨.neg,[22],⟨p019,p002,p018⟩,p002,none⟩,
  ⟨.add,[17,23],⟨p020,p002,p018⟩,p002,none⟩,
  ⟨.neg,[0],⟨p010,p003,p002⟩,p002,none⟩,
  ⟨.add,[3,25],⟨p021,p003,p002⟩,p002,none⟩,
  ⟨.inverse,[24],⟨p022,p023,p024⟩,p002,none⟩,
  ⟨.mul,[26,27],⟨p025,p026,p024⟩,p002,none⟩,
  ⟨.mul,[28,14],⟨p027,p028,p029⟩,p018,none⟩,
  ⟨.neg,[5],⟨p013,p003,p002⟩,p002,none⟩,
  ⟨.add,[29,30],⟨p030,p028,p029⟩,p002,none⟩,
  ⟨.mul,[28,16],⟨p031,p032,p033⟩,p018,none⟩,
  ⟨.neg,[8],⟨p002,p003,p002⟩,p002,none⟩,
  ⟨.add,[32,33],⟨p034,p032,p033⟩,p002,none⟩,
  ⟨.neg,[31],⟨p035,p036,p029⟩,p002,none⟩,
  ⟨.add,[10,35],⟨p037,p038,p039⟩,p004,none⟩,
  ⟨.neg,[34],⟨p040,p041,p033⟩,p002,none⟩,
  ⟨.add,[12,37],⟨p042,p043,p044⟩,p045,none⟩,
  ⟨.neg,[38],⟨p046,p047,p044⟩,p002,none⟩,
  ⟨.neg,[5],⟨p013,p003,p002⟩,p002,none⟩,
  ⟨.add,[31,40],⟨p048,p028,p029⟩,p002,none⟩,
  ⟨.neg,[0],⟨p010,p003,p002⟩,p002,none⟩,
  ⟨.add,[34,42],⟨p031,p032,p033⟩,p002,none⟩,
  ⟨.add,[3,0],⟨p015,p003,p002⟩,p002,none⟩,
  ⟨.mul,[31,5],⟨p049,p050,p029⟩,p002,none⟩,
  ⟨.mul,[34,0],⟨p034,p032,p033⟩,p002,none⟩,
  ⟨.mul,[4,46],⟨p040,p041,p029⟩,p017,none⟩,
  ⟨.add,[45,47],⟨p051,p052,p029⟩,p029,none⟩,
  ⟨.mul,[1,48],⟨p051,p052,p024⟩,p004,none⟩,
  ⟨.neg,[49],⟨p053,p054,p024⟩,p002,none⟩,
  ⟨.add,[44,50],⟨p055,p054,p024⟩,p002,none⟩,
  ⟨.neg,[0],⟨p010,p003,p002⟩,p002,none⟩,
  ⟨.add,[3,52],⟨p021,p003,p002⟩,p002,none⟩,
  ⟨.inverse,[51],⟨p055,p052,p056⟩,p024,none⟩,
  ⟨.mul,[53,54],⟨p057,p058,p056⟩,p002,none⟩,
  ⟨.mul,[55,41],⟨p059,p060,p061⟩,p024,none⟩,
  ⟨.neg,[5],⟨p013,p003,p002⟩,p002,none⟩,
  ⟨.add,[56,57],⟨p062,p060,p061⟩,p002,none⟩,
  ⟨.mul,[55,43],⟨p063,p064,p065⟩,p024,none⟩,
  ⟨.neg,[0],⟨p010,p003,p002⟩,p002,none⟩,
  ⟨.add,[59,60],⟨p066,p064,p065⟩,p002,none⟩,
  ⟨.neg,[36],⟨p067,p068,p039⟩,p002,none⟩,
  ⟨.add,[58,62],⟨p069,p070,p071⟩,p004,none⟩,
  ⟨.neg,[39],⟨p042,p043,p044⟩,p002,none⟩,
  ⟨.add,[61,64],⟨p072,p073,p074⟩,p045,none⟩,
  ⟨.add,[3,0],⟨p015,p003,p002⟩,p002,none⟩,
  ⟨.mul,[58,36],⟨p075,p076,p077⟩,p002,none⟩,
  ⟨.mul,[61,39],⟨p078,p079,p080⟩,p017,none⟩,
  ⟨.mul,[4,68],⟨p081,p082,p077⟩,p017,none⟩,
  ⟨.add,[67,69],⟨p083,p084,p071⟩,p085,none⟩,
  ⟨.mul,[1,70],⟨p083,p084,p086⟩,p004,none⟩,
  ⟨.neg,[71],⟨p087,p088,p086⟩,p002,none⟩,
  ⟨.add,[66,72],⟨p089,p088,p086⟩,p002,none⟩,
  ⟨.neg,[0],⟨p010,p003,p002⟩,p002,none⟩,
  ⟨.add,[3,74],⟨p021,p003,p002⟩,p002,none⟩,
  ⟨.inverse,[73],⟨p090,p091,p092⟩,p093,none⟩,
  ⟨.mul,[75,76],⟨p094,p095,p092⟩,p002,none⟩,
  ⟨.mul,[77,63],⟨p096,p097,p098⟩,p086,none⟩,
  ⟨.neg,[36],⟨p067,p068,p039⟩,p002,none⟩,
  ⟨.add,[78,79],⟨p099,p100,p101⟩,p004,none⟩,
  ⟨.mul,[77,65],⟨p102,p103,p104⟩,p086,none⟩,
  ⟨.neg,[39],⟨p042,p043,p044⟩,p002,none⟩,
  ⟨.add,[81,82],⟨p105,p106,p107⟩,p045,none⟩,
  ⟨.atom,[],⟨p018,p003,p002⟩,p002,some ⟨p018,p003,p002⟩⟩,
  ⟨.mul,[1,5],⟨p108,p003,p002⟩,p002,none⟩,
  ⟨.neg,[85],⟨p109,p003,p002⟩,p002,none⟩,
  ⟨.add,[84,86],⟨p110,p003,p002⟩,p002,none⟩,
  ⟨.mul,[1,36],⟨p037,p038,p111⟩,p004,none⟩,
  ⟨.neg,[88],⟨p067,p068,p111⟩,p002,none⟩,
  ⟨.add,[87,89],⟨p112,p068,p111⟩,p002,none⟩,
  ⟨.neg,[0],⟨p010,p003,p002⟩,p002,none⟩,
  ⟨.add,[90,91],⟨p113,p068,p111⟩,p002,none⟩,
  ⟨.mul,[2,92],⟨p114,p115,p111⟩,p002,none⟩,
  ⟨.neg,[93],⟨p116,p117,p111⟩,p002,none⟩,
  ⟨.add,[0,94],⟨p118,p117,p111⟩,p002,none⟩,
  ⟨.mul,[1,95],⟨p119,p120,p111⟩,p002,none⟩,
  ⟨.mul,[96,80],⟨p121,p122,p123⟩,p004,none⟩,
  ⟨.mul,[92,92],⟨p124,p125,p126⟩,p002,none⟩,
  ⟨.add,[98,3],⟨p127,p125,p126⟩,p002,none⟩,
  ⟨.neg,[1],⟨p128,p003,p002⟩,p002,none⟩,
  ⟨.add,[99,100],⟨p129,p125,p126⟩,p002,none⟩,
  ⟨.mul,[2,101],⟨p130,p131,p126⟩,p002,none⟩,
  ⟨.add,[97,102],⟨p132,p133,p134⟩,p135,none⟩
]

end DiskCovering.N11.Root.RootQuadraticTrace11
