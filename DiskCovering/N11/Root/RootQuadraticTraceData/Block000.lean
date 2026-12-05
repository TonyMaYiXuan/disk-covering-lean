module

public import DiskCovering.N11.Root.CompactPolynomialData
meta import DiskCovering.N11.Root.CompactPolynomialData

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.RootQuadraticTrace11

def p000Payload : CompactData.Payload := ⟨9, "2 0 0 0 1 2 0 0 -1"⟩
def p000 : Poly := polynomialFromCompact11 p000Payload

def p001Payload : CompactData.Payload := ⟨49, "c 0 0 0 -1 0 0 2 2 0 0 4 -1 0 2 @2,4 2 2 0 4 0 -1 2 0 0 1 2 0 2 -2 2 0 4 1 2 2 0 -2 2 2 2 -2 2 4 0 1"⟩
def p001 : Poly := polynomialFromCompact11 p001Payload

def p002Payload : CompactData.Payload := ⟨5, "1 0 0 0 1"⟩
def p002 : Poly := polynomialFromCompact11 p002Payload

def p003Payload : CompactData.Payload := ⟨1, "0"⟩
def p003 : Poly := polynomialFromCompact11 p003Payload

def p004Payload : CompactData.Payload := ⟨5, "1 0 0 0 2"⟩
def p004 : Poly := polynomialFromCompact11 p004Payload

def p005Payload : CompactData.Payload := ⟨5, "1 0 0 1 1"⟩
def p005 : Poly := polynomialFromCompact11 p005Payload

def p006Payload : CompactData.Payload := ⟨5, "1 0 0 2 1"⟩
def p006 : Poly := polynomialFromCompact11 p006Payload

def p007Payload : CompactData.Payload := ⟨5, "1 1 0 0 1"⟩
def p007 : Poly := polynomialFromCompact11 p007Payload

def p008Payload : CompactData.Payload := ⟨13, "3 0 0 0 -1 0 0 2 1 0 2 0 1"⟩
def p008 : Poly := polynomialFromCompact11 p008Payload

def p009Payload : CompactData.Payload := ⟨5, "1 0 1 0 2"⟩
def p009 : Poly := polynomialFromCompact11 p009Payload

def p010Payload : CompactData.Payload := ⟨5, "1 0 0 0 -1"⟩
def p010 : Poly := polynomialFromCompact11 p010Payload

def p011Payload : CompactData.Payload := ⟨9, "2 0 1 0 -2 2 1 0 2"⟩
def p011 : Poly := polynomialFromCompact11 p011Payload

def p012Payload : CompactData.Payload := ⟨9, "2 0 1 0 2 2 1 0 -2"⟩
def p012 : Poly := polynomialFromCompact11 p012Payload

def p013Payload : CompactData.Payload := ⟨5, "1 1 0 0 -1"⟩
def p013 : Poly := polynomialFromCompact11 p013Payload

def p014Payload : CompactData.Payload := ⟨17, "4 0 0 0 -1 0 0 2 1 0 2 0 1 1 1 0 -2"⟩
def p014 : Poly := polynomialFromCompact11 p014Payload

def p015Payload : CompactData.Payload := ⟨9, "2 0 0 0 1 0 0 2 1"⟩
def p015 : Poly := polynomialFromCompact11 p015Payload

def p016Payload : CompactData.Payload := ⟨13, "3 1 0 0 -1 1 0 2 1 1 2 0 1"⟩
def p016 : Poly := polynomialFromCompact11 p016Payload

def p017Payload : CompactData.Payload := ⟨9, "2 0 0 0 -1 2 0 0 1"⟩
def p017 : Poly := polynomialFromCompact11 p017Payload

def p018Payload : CompactData.Payload := ⟨5, "1 0 1 0 1"⟩
def p018 : Poly := polynomialFromCompact11 p018Payload

def p019Payload : CompactData.Payload := ⟨13, "3 1 0 0 1 1 0 2 -1 1 2 0 -1"⟩
def p019 : Poly := polynomialFromCompact11 p019Payload

def p020Payload : CompactData.Payload := ⟨21, "5 0 1 @2,4 2 1 1 0 0 1 1 0 2 -1 1 2 0 -1"⟩
def p020 : Poly := polynomialFromCompact11 p020Payload

def p021Payload : CompactData.Payload := ⟨9, "2 0 0 0 -1 0 0 2 1"⟩
def p021 : Poly := polynomialFromCompact11 p021Payload

def p022Payload : CompactData.Payload := ⟨21, "5 0 2 0 1 0 2 2 1 1 1 0 1 1 1 2 -1 1 3 0 -1"⟩
def p022 : Poly := polynomialFromCompact11 p022Payload

def p023Payload : CompactData.Payload := ⟨5, "1 0 1 0 -1"⟩
def p023 : Poly := polynomialFromCompact11 p023Payload

def p024Payload : CompactData.Payload := ⟨45, "b 0 0 0 1 0 0 2 -2 0 0 4 1 0 2 0 -1 0 2 4 1 0 4 0 1 1 1 0 2 1 1 4 -2 1 3 0 -2 1 3 2 -2 2 2 2 4"⟩
def p024 : Poly := polynomialFromCompact11 p024Payload

def p025Payload : CompactData.Payload := ⟨29, "7 0 2 0 -1 0 2 4 1 1 1 0 -1 1 1 2 2 1 1 4 -1 1 3 0 1 1 3 2 -1"⟩
def p025 : Poly := polynomialFromCompact11 p025Payload

def p026Payload : CompactData.Payload := ⟨9, "2 0 1 @2,4 2 -1"⟩
def p026 : Poly := polynomialFromCompact11 p026Payload

def p027Payload : CompactData.Payload := ⟨77, "j 0 1 @2,4 2 -1 0 1 4 -1 0 1 6 1 0 3 0 -1 0 3 4 1 1 0 0 1 1 0 2 -3 1 0 4 3 1 0 6 -1 1 2 2 4 1 2 4 -4 1 4 0 1 1 4 2 -1 2 1 0 2 2 1 2 -4 2 1 4 2 2 3 0 -2 2 3 2 2"⟩
def p027 : Poly := polynomialFromCompact11 p027Payload

def p028Payload : CompactData.Payload := ⟨29, "7 0 0 0 -1 0 0 2 2 0 0 4 -1 0 2 0 1 0 2 2 -1 1 1 0 -2 1 1 2 2"⟩
def p028 : Poly := polynomialFromCompact11 p028Payload

def p029Payload : CompactData.Payload := ⟨45, "b 0 0 0 2 0 0 2 -4 0 0 4 2 0 2 0 -2 0 2 4 2 0 4 0 2 1 1 0 4 1 1 4 -4 1 3 0 -4 1 3 2 -4 2 2 2 8"⟩
def p029 : Poly := polynomialFromCompact11 p029Payload

def p030Payload : CompactData.Payload := ⟨85, "l 0 1 @2,4 2 -1 0 1 4 -1 0 1 6 1 0 3 0 -1 0 3 4 1 1 0 0 -1 1 0 2 1 1 0 @c,4 6 -1 1 2 0 2 1 2 2 4 1 2 4 -6 1 4 0 -1 1 4 2 -1 2 1 0 -2 2 1 2 -4 2 1 4 6 2 3 0 2 2 3 2 6 3 2 2 -8"⟩
def p030 : Poly := polynomialFromCompact11 p030Payload

def p031Payload : CompactData.Payload := ⟨89, "m 0 0 0 1 0 0 2 -3 0 0 4 3 0 0 6 -1 0 4 0 1 0 4 2 -1 1 1 0 2 1 1 2 -4 1 1 4 2 1 3 0 -2 1 3 2 2 2 0 0 -1 2 0 2 3 2 0 4 -3 2 0 6 1 2 4 0 -1 2 @v,4 1 0 -2 3 1 2 4 3 1 4 -2 3 3 0 2 3 3 2 -2"⟩
def p031 : Poly := polynomialFromCompact11 p031Payload

def p032Payload : CompactData.Payload := ⟨41, "a 0 1 0 -1 0 1 2 2 0 1 4 -1 1 0 0 1 1 0 2 -2 1 0 4 1 1 2 0 -1 1 2 2 1 2 1 0 @6,4 -2"⟩
def p032 : Poly := polynomialFromCompact11 p032Payload

def p033Payload : CompactData.Payload := ⟨89, "m 0 0 0 -2 0 0 2 4 0 0 4 -2 0 2 @2,4 4 -2 0 4 0 -2 1 1 0 -4 1 1 4 4 1 3 0 4 1 3 2 4 2 0 0 2 2 0 2 -4 2 0 4 2 2 2 0 -2 2 2 2 -8 2 2 4 2 2 4 0 2 3 1 0 4 3 1 4 -4 3 3 0 -4 3 3 2 -4 4 2 2 8"⟩
def p033 : Poly := polynomialFromCompact11 p033Payload

def p034Payload : CompactData.Payload := ⟨113, "s 0 0 0 -1 0 0 2 1 0 0 4 1 0 0 6 -1 0 2 @2,4 4 -2 0 4 0 -1 0 4 2 -1 1 1 0 -2 1 1 2 -4 1 1 4 6 1 3 0 2 1 3 2 6 2 0 0 1 2 0 2 -1 2 0 4 -1 2 0 6 1 2 2 0 -2 2 2 2 -8 2 2 4 2 2 4 0 1 2 4 2 1 3 1 0 2 3 1 2 4 3 1 4 -6 3 3 0 -2 3 3 2 -6 4 2 2 8"⟩
def p034 : Poly := polynomialFromCompact11 p034Payload

def p035Payload : CompactData.Payload := ⟨85, "l 0 1 0 -1 0 1 2 1 0 1 4 1 0 1 6 -1 0 3 0 1 0 3 4 -1 1 0 0 1 1 0 2 -1 1 0 @c,4 6 1 1 2 0 -2 1 2 2 -4 1 2 4 6 1 4 0 1 1 4 2 @1i,4 2 2 1 2 4 2 1 4 -6 2 3 0 -2 2 3 2 -6 3 2 2 8"⟩
def p035 : Poly := polynomialFromCompact11 p035Payload

def p036Payload : CompactData.Payload := ⟨29, "7 0 0 0 1 0 0 2 -2 0 0 4 1 0 2 0 -1 0 2 2 1 1 1 0 2 1 1 2 -2"⟩
def p036 : Poly := polynomialFromCompact11 p036Payload

def p037Payload : CompactData.Payload := ⟨89, "m 0 0 0 -1 0 0 2 3 0 0 4 -3 0 0 6 1 0 2 0 1 0 2 2 -2 0 2 4 1 0 4 0 -1 0 4 2 1 0 6 0 1 1 1 0 -3 1 1 2 5 1 1 4 -1 1 1 6 -1 1 3 0 4 1 3 2 -4 1 5 0 -3 1 5 2 -1 2 2 0 -2 2 2 4 2 2 4 0 @7,5"⟩
def p037 : Poly := polynomialFromCompact11 p037Payload

def p038Payload : CompactData.Payload := ⟨29, "7 0 1 @2,4 2 -2 0 1 4 1 0 3 0 -1 0 3 2 1 1 2 0 2 1 2 2 -2"⟩
def p038 : Poly := polynomialFromCompact11 p038Payload

def p039Payload : CompactData.Payload := ⟨45, "b 0 1 0 2 0 1 2 -4 0 1 4 2 0 3 0 -2 0 3 4 2 0 5 0 2 1 2 0 4 1 2 4 -4 1 4 0 -4 1 4 2 -4 2 3 2 8"⟩
def p039 : Poly := polynomialFromCompact11 p039Payload

def p040Payload : CompactData.Payload := ⟨113, "s 0 0 0 1 0 0 2 -1 0 0 4 -1 0 0 6 1 0 2 0 -2 0 2 4 2 0 4 0 1 0 4 2 1 1 1 0 2 1 1 2 4 1 1 4 -6 1 3 0 -2 1 3 2 -6 2 0 0 -1 2 0 2 1 2 0 4 1 2 0 6 -1 2 2 0 2 2 2 2 8 2 2 4 -2 2 4 0 -1 2 4 2 -1 3 1 0 -2 3 1 2 -4 3 1 4 6 3 3 0 2 3 3 2 6 4 2 2 -8"⟩
def p040 : Poly := polynomialFromCompact11 p040Payload

def p041Payload : CompactData.Payload := ⟨41, "a 0 1 @2,4 2 -2 0 1 4 1 1 0 0 -1 1 0 2 2 1 0 4 -1 1 2 0 1 1 2 2 -1 2 1 0 -2 2 1 2 2"⟩
def p041 : Poly := polynomialFromCompact11 p041Payload

def p042Payload : CompactData.Payload := ⟨89, "m 0 1 0 -1 0 1 2 3 0 1 4 -3 0 1 6 1 0 5 0 -1 0 5 2 1 1 2 0 -2 1 2 2 4 1 2 4 -2 1 4 0 2 1 4 2 -2 2 1 0 1 2 1 2 -3 2 1 4 3 2 1 6 -1 2 5 0 1 2 5 2 -1 3 2 0 2 3 2 2 -4 3 2 4 2 3 4 0 -2 3 4 2 2"⟩
def p042 : Poly := polynomialFromCompact11 p042Payload

def p043Payload : CompactData.Payload := ⟨53, "d 0 0 0 -1 0 0 2 2 0 0 4 -1 0 2 @2,4 2 -2 0 4 0 -1 1 1 0 -3 1 1 2 2 1 1 4 1 1 3 0 3 1 3 2 1 2 2 0 -2 2 2 2 -2"⟩
def p043 : Poly := polynomialFromCompact11 p043Payload

def p044Payload : CompactData.Payload := ⟨89, "m 0 1 0 -2 0 1 2 4 0 1 4 -2 0 3 0 2 0 3 4 -2 0 5 0 -2 1 2 0 -4 1 2 4 4 1 4 0 4 1 4 2 4 2 1 0 2 2 1 2 -4 2 1 4 2 2 3 0 -2 2 3 2 -8 2 3 4 2 2 5 0 2 3 2 0 4 3 2 4 -4 3 4 0 -4 3 4 2 -4 4 3 2 8"⟩
def p044 : Poly := polynomialFromCompact11 p044Payload

def p045Payload : CompactData.Payload := ⟨9, "2 0 0 0 -2 2 0 0 2"⟩
def p045 : Poly := polynomialFromCompact11 p045Payload

def p046Payload : CompactData.Payload := ⟨89, "m 0 1 @2,4 2 -3 0 1 4 3 0 1 6 -1 0 5 0 1 0 5 2 -1 1 2 0 2 1 2 2 -4 1 2 4 2 1 4 0 -2 1 4 2 2 2 1 0 -1 2 1 2 3 2 1 4 -3 2 1 6 1 2 5 0 -1 2 5 2 1 3 2 0 -2 3 2 2 4 3 2 4 -2 3 4 0 2 3 4 2 -2"⟩
def p046 : Poly := polynomialFromCompact11 p046Payload

def p047Payload : CompactData.Payload := ⟨53, "d 0 0 0 1 0 0 2 -2 0 0 4 1 0 2 0 -2 0 2 2 2 0 4 0 1 1 1 0 3 1 1 2 -2 1 1 4 -1 1 3 0 -3 1 3 2 -1 2 2 @u,4 2 2"⟩
def p047 : Poly := polynomialFromCompact11 p047Payload

def p048Payload : CompactData.Payload := ⟨85, "l 0 1 @2,4 2 -1 0 1 4 -1 0 1 6 1 0 3 0 -1 0 3 4 1 1 0 0 -3 1 0 2 5 1 0 4 -1 1 0 6 -1 1 2 0 4 1 2 2 4 1 2 4 -8 1 4 0 -3 1 4 2 -1 2 1 0 -6 2 1 2 -4 2 1 4 a 2 3 0 6 2 3 2 a 3 2 2 -g"⟩
def p048 : Poly := polynomialFromCompact11 p048Payload

def p049Payload : CompactData.Payload := ⟨85, "l 1 1 0 1 1 1 2 -1 1 1 4 -1 1 1 6 1 1 3 0 -1 1 3 4 1 2 0 0 -1 2 0 2 1 2 0 @c,4 6 -1 2 2 0 2 2 2 2 4 2 2 4 -6 2 4 0 -1 2 4 2 -1 3 1 0 -2 3 1 2 -4 3 1 4 6 3 3 0 2 3 3 2 6 4 2 2 -8"⟩
def p049 : Poly := polynomialFromCompact11 p049Payload

def p050Payload : CompactData.Payload := ⟨29, "7 1 0 0 -1 1 0 2 2 1 0 4 -1 1 2 0 1 1 2 2 -1 2 1 0 -2 2 1 2 2"⟩
def p050 : Poly := polynomialFromCompact11 p050Payload

def p051Payload : CompactData.Payload := ⟨121, "u 0 0 0 1 0 0 2 -1 0 0 4 -1 0 0 6 1 0 2 0 -2 0 2 4 2 0 4 0 1 0 4 2 1 1 1 0 3 1 1 2 3 1 1 4 -7 1 1 6 1 1 3 0 -3 1 3 2 -6 1 3 4 1 2 0 0 -2 2 0 2 2 2 0 4 2 2 0 6 -2 @9,6 2 c 2 2 4 -8 2 4 0 -2 2 4 2 -2 3 1 0 -4 3 1 2 -8 3 1 4 c 3 3 0 4 3 3 2 c 4 2 2 -g"⟩
def p051 : Poly := polynomialFromCompact11 p051Payload

def p052Payload : CompactData.Payload := ⟨41, "a 0 1 @2,4 2 -2 0 1 4 1 1 0 0 -2 1 0 2 4 1 0 4 -2 1 2 0 2 1 2 2 -2 2 1 0 -4 2 1 2 4"⟩
def p052 : Poly := polynomialFromCompact11 p052Payload

def p053Payload : CompactData.Payload := ⟨121, "u 0 0 0 -1 0 0 2 1 0 0 4 1 0 0 6 -1 0 2 @2,4 4 -2 0 4 0 -1 0 4 2 -1 1 1 0 -3 1 1 2 -3 1 1 4 7 1 1 6 -1 1 3 0 3 1 3 2 6 1 3 4 -1 2 0 0 2 2 0 2 -2 2 0 4 -2 2 0 6 2 2 2 0 -4 2 2 2 -c 2 2 4 8 2 4 0 2 2 4 2 2 3 1 0 4 3 1 2 8 3 1 4 -c 3 3 0 -4 3 3 2 -c 4 2 2 g"⟩
def p053 : Poly := polynomialFromCompact11 p053Payload

def p054Payload : CompactData.Payload := ⟨41, "a 0 1 0 -1 0 1 2 2 0 1 4 -1 1 0 0 2 1 0 2 -4 1 0 4 2 1 2 0 -2 1 2 2 2 2 @d,6 -4"⟩
def p054 : Poly := polynomialFromCompact11 p054Payload

def p055Payload : CompactData.Payload := ⟨105, "q 0 2 0 1 0 2 2 -1 0 2 4 -1 0 2 6 1 1 1 0 -1 1 1 2 -1 1 1 4 5 1 1 6 -3 1 3 0 1 1 3 2 2 1 3 4 -3 2 0 0 2 2 0 2 -2 2 0 4 -2 2 0 6 2 2 2 0 -4 2 2 2 -8 2 2 4 c 2 4 0 2 2 4 2 2 3 1 0 4 3 1 2 8 3 1 4 -c 3 3 0 -4 3 3 2 -c 4 2 2 g"⟩
def p055 : Poly := polynomialFromCompact11 p055Payload

def p056Payload : CompactData.Payload := ⟨173, "17 0 2 0 1 0 2 2 -4 0 2 4 6 0 2 6 -4 0 2 8 1 1 1 0 -4 1 1 2 g 1 1 4 -o 1 1 6 g 1 1 8 -4 1 3 0 4 1 3 2 -c 1 3 4 c 1 3 6 -4 2 0 0 4 2 0 2 -g 2 0 4 o 2 0 6 -g 2 0 8 4 2 2 0 -8 2 2 2 14 2 2 4 -1k 2 2 6 o 2 4 0 4 2 4 2 -8 2 4 4 4 3 1 0 8 3 1 2 -1k 3 1 4 2g 3 1 6 -14 3 3 0 -8 3 3 2 1c 3 3 4 -14 4 0 2 g 4 0 4 -w 4 0 6 g 4 2 2 -2o 4 2 4 2o 4 4 2 g 5 1 2 1s 5 1 4 -1s 5 3 2 -1s 6 2 2 1s"⟩
def p056 : Poly := polynomialFromCompact11 p056Payload

def p057Payload : CompactData.Payload := ⟨125, "v 0 2 0 -1 0 2 2 2 0 2 6 -2 0 2 8 1 1 1 0 1 1 1 4 -6 1 1 6 8 1 1 8 -3 1 3 0 -1 1 3 2 -1 1 3 4 5 1 3 6 -3 2 0 0 -2 2 0 2 4 2 0 6 -4 2 0 8 @1m,4 4 2 2 2 4 2 2 4 -k 2 2 6 c 2 4 0 -2 2 4 4 2 3 1 0 -4 3 1 2 -4 3 1 4 k 3 1 6 -c 3 3 0 4 3 3 2 8 3 3 4 -c 4 2 2 -g 4 2 4 g"⟩
def p057 : Poly := polynomialFromCompact11 p057Payload

def p058Payload : CompactData.Payload := ⟨57, "e 0 1 0 -1 0 1 2 3 0 1 4 -3 0 1 6 1 1 0 0 2 1 0 2 -6 1 0 4 6 1 0 6 -2 1 2 0 -2 1 2 2 4 1 2 4 -2 2 1 0 4 2 1 2 -8 2 1 4 4"⟩
def p058 : Poly := polynomialFromCompact11 p058Payload

def p059Payload : CompactData.Payload := ⟨213, "1h 0 1 0 -1 0 1 2 5 0 1 4 -a 0 1 6 a 0 1 8 -5 0 1 a 1 0 3 0 1 0 3 2 -4 0 3 4 6 0 3 6 -4 0 3 8 1 1 0 0 2 1 0 2 -a 1 0 4 k 1 0 6 -k 1 0 8 a 1 0 a -2 1 2 0 -2 1 2 2 g 1 2 4 -10 1 2 6 w 1 2 8 -a 1 4 0 2 1 4 2 -6 1 4 4 6 1 4 6 -2 2 1 2 -o 2 1 4 20 2 1 6 -20 2 1 8 o 2 3 2 o 2 3 4 -1c 2 3 6 o 3 0 0 4 3 0 4 -o 3 0 6 w 3 0 8 -c 3 2 0 -8 3 2 2 -1k 3 2 4 3s 3 2 6 -20 3 4 0 4 3 4 2 8 3 4 4 -c 4 1 0 8 4 1 2 14 4 1 4 -2w 4 1 6 1k 4 3 0 -8 4 3 2 -1c 4 3 4 1k 5 2 2 1s 5 2 4 -1s"⟩
def p059 : Poly := polynomialFromCompact11 p059Payload

def p060Payload : CompactData.Payload := ⟨57, "e 1 1 0 4 1 1 2 -c 1 1 4 c 1 1 6 -4 2 0 0 -4 2 0 2 c 2 0 4 -c 2 0 6 4 2 2 0 4 2 2 2 -8 2 2 4 4 3 1 0 -8 3 1 2 g 3 1 4 -8"⟩
def p060 : Poly := polynomialFromCompact11 p060Payload

def p061Payload : CompactData.Payload := ⟨173, "17 0 2 @2,4 2 -8 0 2 4 c 0 2 6 -8 0 2 8 2 1 1 0 -8 1 1 2 w 1 1 4 -1c 1 1 6 w 1 1 8 -8 1 3 0 8 1 3 2 -o 1 3 4 o 1 3 6 -8 2 0 0 8 2 0 2 -w 2 0 4 1c 2 0 6 -w 2 0 8 8 2 2 0 -g 2 2 2 28 2 2 4 -34 2 2 6 1c 2 4 0 8 2 4 2 -g 2 4 4 8 3 1 0 g 3 1 2 -34 3 1 4 4w 3 1 6 -28 3 3 0 -g 3 3 2 2o 3 3 4 -28 4 0 2 w 4 0 4 -1s 4 0 6 w 4 2 2 -5c 4 2 4 5c 4 4 2 w 5 1 2 3k 5 1 4 -3k 5 3 2 -3k 6 2 2 3k"⟩
def p061 : Poly := polynomialFromCompact11 p061Payload

def p062Payload : CompactData.Payload := ⟨257, "1s 0 1 0 -1 0 1 2 5 0 1 4 -a 0 1 6 a 0 1 8 -5 0 1 a 1 0 3 0 1 0 3 2 -4 0 3 4 6 0 3 6 -4 0 3 8 1 1 0 0 2 1 0 2 -a 1 0 4 k 1 0 6 -k 1 0 8 a 1 0 a -2 1 2 0 -4 1 2 2 o 1 2 4 -1c 1 2 6 14 1 2 8 -c 1 4 0 2 1 4 2 -6 1 4 4 6 1 4 6 -2 2 1 0 8 2 1 2 -1k 2 1 4 3c 2 1 6 -2w 2 1 8 w 2 3 0 -8 2 3 2 1c 2 3 4 -20 2 3 6 w 3 0 0 -4 3 0 2 w 3 0 4 -20 3 0 6 1s 3 0 8 -k 3 2 0 8 3 2 2 -3s 3 2 4 6w 3 2 6 -3c 3 4 0 -4 3 4 2 o 3 4 4 -k 4 1 0 -8 4 1 2 48 4 1 4 -7s 4 1 6 3s 4 3 0 8 4 3 2 -40 4 3 4 3s 5 0 2 -w 5 0 4 1s 5 0 6 -w 5 2 2 74 5 2 4 -74 5 4 2 -w 6 1 2 -3k 6 1 4 3k 6 3 2 3k 7 2 2 -3k"⟩
def p062 : Poly := polynomialFromCompact11 p062Payload

def p063Payload : CompactData.Payload := ⟨221, "1j 0 2 0 -2 0 2 2 8 0 2 4 -c 0 2 6 8 0 2 8 -2 1 1 0 4 1 1 2 -g 1 1 4 o 1 1 6 -g 1 1 8 4 1 3 0 -4 1 3 2 c 1 3 4 -c 1 3 6 4 2 0 0 -4 2 0 2 g 2 0 4 -o 2 0 6 g 2 0 8 -4 2 2 0 a 2 2 2 -w 2 2 4 10 2 2 6 -g 2 2 8 2 2 4 0 -4 2 4 2 8 2 4 4 -4 3 1 0 -c 3 1 2 14 3 1 4 -1c 3 1 6 o 3 1 8 -4 3 3 0 c 3 3 2 -s 3 3 4 k 3 3 6 -4 4 0 0 4 4 0 2 -g 4 0 4 o 4 0 6 -g 4 0 8 4 4 2 0 -8 4 2 2 o 4 2 4 -o 4 2 6 8 4 4 0 4 4 4 2 -8 4 4 4 4 5 1 0 8 5 1 2 -o 5 1 4 o 5 1 6 -8 5 3 0 -8 5 3 2 g 5 3 4 -8"⟩
def p063 : Poly := polynomialFromCompact11 p063Payload

def p064Payload : CompactData.Payload := ⟨113, "s 0 1 0 -1 0 1 2 4 0 1 4 -6 0 1 6 4 0 1 8 -1 1 0 0 2 1 0 2 -8 1 0 4 c 1 0 6 -8 1 0 8 2 1 2 0 -2 1 2 2 6 1 2 4 -6 1 2 6 2 2 @l,6 -o 2 1 4 o 2 1 6 -8 3 0 0 -4 3 0 2 c 3 0 4 -c 3 0 6 4 3 2 0 4 3 2 2 -8 3 2 4 4 4 1 0 -8 4 1 2 g 4 1 4 -8"⟩
def p064 : Poly := polynomialFromCompact11 p064Payload

def p065Payload : CompactData.Payload := ⟨261, "1t 0 2 0 -2 0 2 2 8 0 2 4 -c 0 2 6 8 0 2 8 -2 1 1 0 8 1 1 2 -w 1 1 4 1c 1 1 6 -w 1 1 8 8 1 3 0 -8 1 3 2 o 1 3 4 -o 1 3 6 8 2 0 0 -8 2 0 2 w 2 0 4 -1c 2 0 6 w 2 0 8 -8 2 2 0 i 2 2 2 -2g 2 2 4 3g 2 2 6 -1k 2 2 8 2 2 4 0 -8 2 4 2 g 2 4 4 -8 3 1 0 -o 3 1 2 40 3 1 4 -68 3 1 6 34 3 1 8 -8 3 3 0 o 3 3 2 -3c 3 3 4 2w 3 3 6 -8 4 0 0 8 4 0 2 -1s 4 0 4 34 4 0 6 -1s 4 0 8 8 4 2 0 -g 4 2 2 7k 4 2 4 -8g 4 2 6 1c 4 4 0 8 4 4 2 -1c 4 4 4 8 5 1 0 g 5 1 2 -6o 5 1 4 8g 5 1 6 -28 5 3 0 -g 5 3 2 68 5 3 4 -28 6 0 2 w 6 0 4 -1s 6 0 6 w 6 2 2 -8w 6 2 4 5c 6 4 2 w 7 1 2 3k 7 1 4 -3k 7 3 2 -3k 8 2 2 3k"⟩
def p065 : Poly := polynomialFromCompact11 p065Payload

def p066Payload : CompactData.Payload := ⟨237, "1n 1 1 0 -4 1 1 2 g 1 1 4 -o 1 1 6 g 1 1 8 -4 1 3 0 4 1 3 2 -c 1 3 4 c 1 3 6 -4 2 0 0 4 2 0 2 -g 2 0 4 o 2 0 6 -g 2 0 8 4 2 2 0 -8 2 2 2 1k 2 2 4 -2g 2 2 6 14 2 4 0 4 2 4 2 -8 2 4 4 4 3 1 0 c 3 1 2 -2w 3 1 4 4w 3 1 6 -2g 3 1 8 4 3 3 0 -c 3 3 2 2k 3 3 4 -2c 3 3 6 4 4 0 0 -4 4 0 2 1c 4 0 4 -2g 4 0 6 1c 4 0 8 -4 4 @2h,6 -6w 4 2 4 7s 4 2 6 -14 4 4 0 -4 4 4 2 14 4 4 4 -4 5 1 0 -8 5 1 2 60 5 1 4 -7s 5 1 6 20 5 3 0 8 5 3 2 -5s 5 3 4 20 6 0 2 -w 6 0 4 1s 6 0 6 -w 6 2 2 8w 6 2 4 -5c 6 4 2 -w 7 1 2 -3k 7 1 4 3k 7 3 2 3k 8 2 2 -3k"⟩
def p066 : Poly := polynomialFromCompact11 p066Payload

def p067Payload : CompactData.Payload := ⟨89, "m 0 0 0 1 0 0 2 -3 0 0 4 3 0 0 6 -1 0 2 0 -1 0 2 2 2 0 2 4 -1 0 4 0 1 0 4 2 -1 0 6 0 -1 1 1 0 3 1 1 2 -5 1 1 4 1 1 1 6 1 1 3 0 -4 1 3 2 4 1 5 0 3 1 5 2 1 @1e,4 2 2 4 -2 2 4 0 -2 2 4 2 -2"⟩
def p067 : Poly := polynomialFromCompact11 p067Payload

def p068Payload : CompactData.Payload := ⟨29, "7 0 1 0 -1 0 1 2 2 0 1 4 -1 0 3 0 1 0 3 2 -1 1 2 0 -2 1 2 2 2"⟩
def p068 : Poly := polynomialFromCompact11 p068Payload

def p069Payload : CompactData.Payload := ⟨749, "57 0 4 0 1 0 4 2 -5 0 4 4 9 0 4 6 -5 0 4 8 -5 0 4 a 9 0 4 c -5 0 4 e 1 0 6 0 -1 0 6 2 4 0 6 4 -5 0 6 8 5 0 6 a -4 0 6 c 1 1 1 0 -2 1 1 2 e 1 1 4 -16 1 1 6 1y 1 1 8 -1y 1 1 a 16 1 1 c -e 1 1 e 2 1 3 0 3 1 3 2 -d 1 3 4 n 1 3 6 -p 1 3 8 p 1 3 a -n 1 3 c d 1 3 e -3 1 5 4 -g 1 5 6 1s 1 5 8 -2o 1 5 a 1s 1 5 c -g 1 7 0 3 1 7 2 -7 1 7 4 6 1 7 6 -6 1 7 8 7 1 7 a -3 1 9 0 -2 1 9 2 6 1 9 4 -6 1 9 6 2 2 0 0 4 2 0 2 -s 2 0 4 2c 2 0 6 -3w 2 0 8 3w 2 0 a -2c 2 0 c s 2 0 e -4 2 2 0 -c 2 2 2 1s 2 2 4 -3w 2 2 6 4g 2 2 8 -2s 2 2 a w 2 2 c -4 2 4 0 i 2 4 2 -1o 2 4 4 3a 2 4 6 -6g 2 4 8 8u 2 4 a -64 2 4 c 1m 2 6 0 -i 2 6 2 16 2 6 4 -24 2 6 6 4c 2 6 8 -4i 2 6 a 1m 2 8 0 c 2 8 2 -s 2 8 4 k 2 8 6 -4 2 a 0 -4 2 a 2 8 2 a 4 -4 3 1 0 g 3 1 2 -30 3 1 4 88 3 1 6 -bo 3 1 8 8w 3 1 a -38 3 1 c 8 3 1 e 4 3 3 0 -10 3 3 2 3k 3 3 4 -5w 3 3 6 80 3 3 8 -98 3 3 a 68 3 3 c -1o 3 5 0 14 3 5 2 -28 3 5 4 7k 3 5 6 -kg 3 5 8 lk 3 5 a -7k 3 7 0 -10 3 7 2 1k 3 7 4 -1s 3 7 6 2w 3 7 8 -1o 3 9 0 g 3 9 2 -18 3 9 4 o 3 9 6 4 4 0 2 g 4 0 4 -28 4 0 6 4g 4 0 8 -4g 4 0 a 28 4 0 c -g 4 2 0 g 4 2 2 -3c 4 2 4 8o 4 2 6 -a8 4 2 8 5c 4 2 a -o 4 2 c -8 4 4 0 -14 4 4 2 1s 4 4 4 -b4 4 4 6 xs 4 4 8 -zs 4 4 a cg 4 6 0 14 4 6 2 -o 4 6 4 ag 4 6 6 -nc 4 6 8 cg 4 8 0 -g 4 8 2 20 4 8 4 -1c 4 8 6 -8 4 a 2 -g 5 1 2 28 5 1 4 -8g 5 1 6 bk 5 1 8 -68 5 1 a g 5 1 c g 5 3 2 -g 5 3 4 74 5 3 6 -io 5 3 8 hs 5 3 a -5s 5 5 2 -1s 5 5 4 -qo 5 5 6 1mo 5 5 8 -u8 5 7 2 -g 5 7 4 68 5 7 6 -5s 5 9 2 28 5 9 4 g 6 2 2 2o 6 2 4 -74 6 2 6 5c 6 2 a -w 6 4 2 1s 6 4 4 n4 6 4 6 -1fk 6 4 8 qo 6 6 2 -1s 6 6 4 -ow 6 6 6 qo 6 8 2 -2o 6 8 4 -w 7 3 2 -1s 7 3 4 -1s 7 3 6 8w 7 3 8 -5c 7 5 2 3k 7 5 4 zk 7 5 6 -134 7 7 2 -1s 7 7 4 -5c 8 4 2 -3k 8 4 4 -e8 8 4 6 hs 8 6 2 3k 8 6 4 hs 9 5 4 -e8"⟩
def p069 : Poly := polynomialFromCompact11 p069Payload

def p070Payload : CompactData.Payload := ⟨401, "2s 0 3 0 -1 0 3 2 6 0 3 4 -f 0 3 6 k 0 3 8 -f 0 3 a 6 0 3 c -1 0 5 0 1 0 5 2 -5 0 5 4 a 0 5 6 -a 0 5 8 5 0 5 a -1 1 2 0 8 1 2 2 -18 1 2 4 2s 1 2 6 -3c 1 2 8 28 1 2 a -s 1 2 c 4 1 4 0 -e 1 4 2 1q 1 4 4 -30 1 4 6 2k 1 4 8 -12 1 4 a 6 1 6 0 8 1 6 2 -s 1 6 4 10 1 6 6 -k 1 6 8 4 2 1 0 -8 2 1 2 18 2 1 4 -2s 2 1 6 3c 2 1 8 -28 2 1 a s 2 1 c -4 2 3 0 10 2 3 2 -4o 2 3 4 8o 2 3 6 -80 2 3 8 3o 2 3 a -o 2 5 0 -10 2 5 2 3o 2 5 4 -50 2 5 6 30 2 5 8 -o 2 7 0 8 2 7 2 -k 2 7 4 g 2 7 6 -4 3 2 0 -w 3 2 2 4o 3 2 4 -9s 3 2 6 a8 3 2 8 -5c 3 2 a 14 3 4 0 1k 3 4 2 -74 3 4 4 c0 3 4 6 -8w 3 4 8 2g 3 6 0 -w 3 6 2 2w 3 6 4 -34 3 6 6 14 4 1 2 -g 4 1 4 1s 4 1 6 -2o 4 1 8 1s 4 1 a -g 4 3 0 -w 4 3 2 74 4 3 4 -g0 4 3 6 e8 4 3 8 -4g 4 5 0 w 4 5 2 -68 4 5 4 9s 4 5 6 -4g 4 7 2 g 4 7 4 -g 5 2 2 -2o 5 2 4 80 5 2 6 -80 5 2 8 2o 5 4 2 80 5 4 4 -g0 5 4 6 80 5 6 2 -2o 5 6 4 2o 6 3 2 -5c 6 3 4 ao 6 3 6 -5c 6 5 2 5c 6 5 4 -5c 7 4 2 -3k 7 4 4 3k"⟩
def p070 : Poly := polynomialFromCompact11 p070Payload

def p071Payload : CompactData.Payload := ⟨561, "3w 0 3 0 2 0 3 2 -c 0 3 4 u 0 3 6 -14 0 3 8 u 0 3 a -c 0 3 c 2 0 5 0 -2 0 5 2 8 0 5 4 -a 0 5 8 a 0 5 a -8 0 5 c 2 0 7 0 2 0 7 2 -8 0 7 4 c 0 7 6 -8 0 7 8 2 1 2 0 -8 1 2 2 1c 1 2 4 -3c 1 2 6 4g 1 2 8 -3c 1 2 a 1c 1 2 c -8 1 4 0 k 1 4 2 -2g 1 4 4 3w 1 4 6 -28 1 4 8 -k 1 4 a 14 1 4 c -c 1 6 0 -k 1 6 2 1w 1 6 4 -20 1 6 6 8 1 6 8 s 1 6 a -c 1 8 0 8 1 8 2 -o 1 8 4 o 1 8 6 -8 2 1 0 @2t,4 -1c 2 1 4 3c 2 1 6 -4g 2 1 8 3c 2 1 a -1c 2 1 c 8 2 3 0 -14 2 3 2 5s 2 3 4 -bc 2 3 6 9s 2 3 8 -2g 2 3 a -1c 2 3 c o 2 5 0 1s 2 5 2 -6g 2 5 4 68 2 5 6 28 2 5 8 -68 2 5 a 2g 2 7 0 -14 2 7 2 3k 2 7 4 -34 2 7 8 o 2 9 0 8 2 9 2 -g 2 9 4 8 3 2 0 w 3 2 2 -5s 3 2 4 ds 3 2 6 -f4 3 2 8 74 3 2 a -g 3 2 c -g 3 4 0 -28 3 4 2 bk 3 4 4 -f4 3 4 6 -1s 3 4 8 ds 3 4 a -68 3 6 0 28 3 6 2 -9c 3 6 4 5s 3 6 6 7k 3 6 8 -68 3 8 0 -w 3 8 2 34 3 8 4 -1s 3 8 6 -g 4 1 2 w 4 1 4 -3k 4 1 6 5c 4 1 8 -3k 4 1 a w 4 3 0 w 4 3 2 -bk 4 3 4 n4 4 3 6 -8w 4 3 8 -9s 4 3 a 68 4 5 0 -1s 4 5 2 g0 4 5 4 -74 4 5 6 -qo 4 5 8 jk 4 7 0 w 4 7 2 -9s 4 7 4 2o 4 7 6 68 4 9 2 w 5 2 2 5c 5 2 4 -e8 5 2 6 ao 5 2 a -1s 5 4 2 -hs 5 4 4 ao 5 4 6 w0 5 4 8 -ow 5 6 2 hs 5 6 4 74 5 6 6 -ow 5 8 2 -5c 5 8 4 -1s 6 3 2 ao 6 3 4 -ao 6 3 6 -ao 6 3 8 ao 6 5 2 -hs 6 5 4 -lc 6 5 6 134 6 7 2 ao 6 7 4 ao 7 4 2 74 7 4 4 e8 7 4 6 -lc 7 6 2 -74 7 6 4 -lc 8 5 4 e8"⟩
def p071 : Poly := polynomialFromCompact11 p071Payload

def p072Payload : CompactData.Payload := ⟨753, "58 0 3 0 -1 0 3 2 7 0 3 4 -l 0 3 6 z 0 3 8 -z 0 3 a l 0 3 c -7 0 3 e 1 0 7 0 -1 0 7 2 5 0 7 4 -a 0 7 6 a 0 7 8 -5 0 7 a 1 1 2 2 -4 1 2 4 o 1 2 6 -1o 1 2 8 28 1 2 a -1o 1 2 c o 1 2 e -4 1 4 0 2 1 4 4 -u 1 4 6 28 1 4 8 -2i 1 4 a 1c 1 4 c -a 1 6 0 -2 1 6 2 -2 1 6 4 s 1 6 6 -1g 1 6 8 12 1 6 a -a 1 8 2 4 1 8 4 -c 1 8 6 c 1 8 8 -4 2 1 2 4 2 1 4 -o 2 1 6 1o 2 1 8 -28 2 1 a 1o 2 1 c -o 2 1 e 4 2 3 0 -3 2 3 2 1 2 3 4 21 2 3 6 -6r 2 3 8 93 2 3 a -5p 2 3 c 1f 2 3 e -1 2 5 0 8 2 5 2 -g 2 5 4 -28 2 5 6 74 2 5 8 -6w 2 5 a 28 2 7 0 -3 2 7 2 -5 2 7 4 1u 2 7 6 -2y 2 7 8 1d 2 7 a -1 2 9 2 4 2 9 4 -8 2 9 6 4 3 2 2 -4 3 2 4 -1c 3 2 6 6k 3 2 8 -ao 3 2 a 7o 3 2 c -28 3 2 e 4 3 4 0 -a 3 4 2 28 3 4 4 32 3 4 6 -k0 3 4 8 nm 3 4 a -8w 3 4 c a 3 6 0 a 3 6 2 -1y 3 6 4 -50 3 6 6 f0 3 6 8 -8m 3 6 a a 3 8 2 4 3 8 4 1o 3 8 6 -1w 3 8 8 4 4 1 2 c 4 1 4 -o 4 1 6 -s 4 1 8 34 4 1 a -30 4 1 c 14 4 1 e -4 4 3 0 4 4 3 2 -48 4 3 4 c 4 3 6 og 4 3 8 -ys 4 3 a fc 4 3 c -18 4 5 0 -8 4 5 2 7k 4 5 4 b4 4 5 6 -1a8 4 5 8 u0 4 5 a -28 4 7 0 4 4 7 2 -40 4 7 4 -7s 4 7 6 cw 4 7 8 -18 4 9 2 c 4 9 4 o 4 9 6 -4 5 2 2 2w 5 2 4 -2w 5 2 6 -a8 5 2 8 j4 5 2 a -ag 5 2 c 1k 5 4 0 8 5 4 2 -cw 5 4 4 -cw 5 4 6 1z4 5 4 8 -1h4 5 4 a 7k 5 6 0 -8 5 6 2 co 5 6 4 pk 5 6 6 -19k 5 6 8 7k 5 8 2 -2w 5 8 4 -5s 5 8 6 1k 6 1 2 -g 6 1 4 1c 6 1 6 -w 6 1 8 -w 6 1 a 1c 6 1 c -g 6 3 2 9c 6 3 4 3k 6 3 6 -19c 6 3 8 16o 6 3 a -a8 6 5 2 -hs 6 5 4 -18g 6 5 6 2dc 6 5 8 -n4 6 7 2 9c 6 7 4 m8 6 7 6 -a8 6 9 2 -g 6 9 4 -g 7 2 2 -2o 7 2 4 3k 7 2 6 5c 7 2 8 -ao 7 2 a 4g 7 4 2 e8 7 4 4 w0 7 4 6 -268 7 4 8 w0 7 6 2 -e8 7 6 4 -1a8 7 6 6 w0 7 8 2 2o 7 8 4 4g 8 3 2 -5c 8 3 4 -5c 8 3 6 qo 8 3 8 -g0 8 5 2 ao 8 5 4 1ds 8 5 6 -1a8 8 7 2 -5c 8 7 4 -g0 9 4 2 -3k 9 4 4 -lc 9 4 6 ow 9 6 2 3k 9 6 4 ow a 5 4 -e8"⟩
def p072 : Poly := polynomialFromCompact11 p072Payload

def p073Payload : CompactData.Payload := ⟨585, "42 0 2 0 -2 0 2 2 c 0 2 4 -u 0 2 6 14 0 2 8 -u 0 2 a c 0 2 c -2 0 4 0 3 0 4 2 -e 0 4 4 p 0 4 6 -k 0 4 8 5 0 4 a 2 0 4 c -1 0 6 0 -2 0 6 2 8 0 6 4 -c 0 6 6 8 0 6 8 -2 1 1 0 6 1 1 2 -10 1 1 4 2i 1 1 6 -3c 1 1 8 2i 1 1 a -10 1 1 c 6 1 3 0 -l 1 3 2 2s 1 3 4 -55 1 3 6 4g 1 3 8 -1j 1 3 a -4 1 3 c 5 1 5 0 l 1 5 2 -27 1 5 4 2y 1 5 6 -1i 1 5 8 1 1 5 a 5 1 7 0 -6 1 7 2 i 1 7 4 -i 1 7 6 6 2 0 0 -4 2 0 2 o 2 0 4 -1o 2 0 6 28 2 0 8 -1o 2 0 a o 2 0 c -4 2 2 0 14 2 2 2 -5s 2 2 4 bs 2 2 6 -bk 2 2 8 54 2 2 a -g 2 2 c -8 2 4 0 -1u 2 4 2 7e 2 4 4 -ac 2 4 6 50 2 4 8 m 2 4 a -u 2 6 0 14 2 6 2 -3k 2 6 4 3k 2 6 6 -w 2 6 8 -8 2 8 0 -4 2 8 @2,4 4 -4 3 1 0 -o 3 1 2 44 3 1 4 -9o 3 1 6 aw 3 1 8 -5s 3 1 a 10 3 1 c 4 3 3 0 2k 3 3 2 -cw 3 3 4 lk 3 3 6 -cw 3 3 8 -4 3 3 a 1s 3 5 0 -2k 3 5 2 ac 3 5 4 -b8 3 5 6 1o 3 5 8 1s 3 7 0 o 3 7 2 -24 3 7 4 1c 3 7 6 4 4 0 2 -g 4 0 4 1s 4 0 6 -2o 4 0 8 1s 4 0 a -g 4 2 0 -1c 4 2 2 aw 4 2 4 -n4 4 2 6 hc 4 2 8 -28 4 2 a -1k 4 4 0 2g 4 4 2 -hc 4 4 4 m8 4 4 6 -28 4 4 8 -54 4 6 0 -1c 4 6 2 88 4 6 4 -5c 4 6 6 -1k 4 8 2 -g 5 1 2 -34 5 1 4 8w 5 1 6 -80 5 1 8 1s 5 1 a g 5 3 0 -w 5 3 2 hs 5 3 4 -qo 5 3 6 3k 5 3 8 68 5 5 0 w 5 5 2 -gw 5 5 4 9s 5 5 6 68 5 7 2 34 5 7 4 g 6 2 2 -80 6 2 4 dc 6 2 6 -2o 6 2 8 -2o 6 4 2 io 6 4 4 -8w 6 4 6 -9s 6 6 2 -80 6 6 4 -2o 7 3 2 -8w 7 3 4 3k 7 3 6 5c 7 5 2 8w 7 5 4 5c 8 4 2 -3k 8 4 4 -3k"⟩
def p073 : Poly := polynomialFromCompact11 p073Payload

def p074Payload : CompactData.Payload := ⟨773, "5d 0 3 0 -2 0 3 2 c 0 3 4 -u 0 3 6 14 0 3 8 -u 0 3 a c 0 3 c -2 0 5 0 2 0 5 2 -8 0 5 4 a 0 5 8 -a 0 5 a 8 0 5 c -2 0 7 0 -2 0 7 2 8 0 7 4 -c 0 7 6 8 0 7 8 -2 1 2 0 8 1 2 2 -1c 1 2 4 3c 1 2 6 -4g 1 2 8 3c 1 2 a -1c 1 2 c 8 1 4 0 -k 1 4 2 2g 1 4 4 -3w 1 4 6 28 1 4 8 k 1 4 a -14 1 4 c c 1 6 0 k 1 6 2 -1w 1 6 4 20 1 6 6 -8 1 6 8 -s 1 6 a c 1 8 0 -8 1 8 2 o 1 8 4 -o 1 8 6 8 2 1 0 -8 2 1 2 1c 2 1 4 -3c 2 1 6 4g 2 1 8 -3c 2 1 a 1c 2 1 c -8 2 3 0 16 2 3 2 -64 2 3 4 c6 2 3 6 -aw 2 3 8 3a 2 3 a 10 2 3 c -m 2 5 0 -1u 2 5 2 6o 2 5 4 -6i 2 5 6 -28 2 5 8 6i 2 5 a -2o 2 5 c 2 2 7 0 16 2 7 2 -3s 2 7 4 3g 2 7 6 -8 2 7 8 -m 2 9 0 -8 2 9 2 g 2 9 4 -8 3 2 0 -14 3 2 2 74 3 2 4 -h4 3 2 6 jk 3 2 8 -ag 3 2 a 1s 3 2 c 8 3 4 0 2s 3 4 2 -e0 3 4 4 j0 3 4 6 -g 3 4 8 -ec 3 4 a 7c 3 4 c -c 3 6 0 -2s 3 6 2 b8 3 6 4 -7s 3 6 6 -7c 3 6 8 70 3 6 a -c 3 8 0 14 3 8 2 -3s 3 8 4 2g 3 8 6 8 4 1 0 8 4 1 2 -28 4 1 4 6w 4 1 6 -9s 4 1 8 6w 4 1 a -28 4 1 c 8 4 3 0 -20 4 3 2 hc 4 3 4 -yg 4 3 6 io 4 3 8 7c 4 3 a -7k 4 3 c o 4 5 0 3k 4 5 2 -mg 4 5 4 dc 4 5 6 sw 4 5 8 -ps 4 5 a 2g 4 7 0 -20 4 7 2 dc 4 7 4 -5s 4 7 6 -68 4 7 8 o 4 9 0 8 4 9 2 -1c 4 9 4 8 5 2 0 w 5 2 2 -b4 5 2 4 s0 5 2 6 -ps 5 2 8 74 5 2 a 1c 5 2 c -g 5 4 0 -28 5 4 2 tc 5 4 4 -ps 5 4 6 -xs 5 4 8 12o 5 4 a -68 5 6 0 28 5 6 2 -r4 5 6 4 -1c 5 6 6 wg 5 6 8 -68 5 8 0 -w 5 8 2 8g 5 8 6 -g 6 1 2 w 6 1 4 -3k 6 1 6 5c 6 1 8 -3k 6 1 a w 6 3 0 w 6 3 2 -m8 6 3 4 xs 6 3 6 1s 6 3 8 -kg 6 3 a 68 6 5 0 -1s 6 5 2 xs 6 5 4 e8 6 5 6 -1ts 6 5 8 jk 6 7 0 w 6 7 2 -kg 6 7 4 -80 6 7 6 68 6 9 2 w 7 2 2 5c 7 2 4 -e8 7 2 6 ao 7 2 a -1s 7 4 2 -ow 7 4 4 -3k 7 4 6 1hc 7 4 8 -ow 7 6 2 ow 7 6 4 sg 7 6 6 -ow 7 8 2 -5c 7 8 4 -1s 8 3 2 ao 8 3 4 -ao 8 3 6 -ao 8 3 8 ao 8 5 2 -hs 8 5 4 -zk 8 5 6 134 8 7 2 ao 8 7 4 ao 9 4 2 74 9 4 4 e8 9 4 6 -lc 9 6 2 -74 9 6 4 -lc a 5 4 e8"⟩
def p074 : Poly := polynomialFromCompact11 p074Payload

def p075Payload : CompactData.Payload := ⟨1021, "73 0 1 @2,4 2 -8 0 1 4 s 0 1 6 -1k 0 1 8 1y 0 1 a -1k 0 1 c s 0 1 e -8 0 1 g 1 0 3 0 -2 0 3 2 e 0 3 4 -16 0 3 6 1y 0 3 8 -1y 0 3 a 16 0 3 c -e 0 3 e 2 0 5 0 2 0 5 2 -c 0 5 4 u 0 5 6 -14 0 5 8 u 0 5 a -c 0 5 c 2 0 7 0 -2 0 7 2 a 0 7 4 -k 0 7 6 k 0 7 8 -a 0 7 a 2 0 9 0 1 0 9 2 -4 0 9 4 6 0 9 6 -4 0 9 8 1 1 0 0 -2 1 0 2 g 1 0 4 -1k 1 0 6 34 1 0 8 -3w 1 0 a 34 1 0 c -1k 1 0 e g 1 0 g -2 1 2 0 5 1 2 2 -16 1 2 4 42 1 2 6 -7m 1 2 8 8c 1 2 a -5a 1 2 c 1q 1 2 e -6 1 2 g -1 1 4 0 -3 1 4 2 15 1 4 4 -4f 1 4 6 7x 1 4 8 -7d 1 4 a 3f 1 4 c -l 1 4 e -1 1 6 0 3 1 6 2 -12 1 6 4 3d 1 6 6 -4k 1 6 8 2t 1 6 a -m 1 6 c -1 1 8 0 -5 1 8 2 r 1 8 4 -1e 1 8 6 12 1 8 8 -9 1 8 a -1 1 a 0 2 1 a 2 -6 1 a 4 6 1 a 6 -2 2 1 0 -a 2 1 2 2k 2 1 4 -9g 2 1 6 ik 2 1 8 -l4 2 1 a dw 2 1 c -4s 2 1 e k 2 1 g 2 2 3 0 e 2 3 2 -4m 2 3 4 gu 2 3 6 -sm 2 3 8 oq 2 3 a -9u 2 3 c q 2 3 e e 2 5 0 -8 2 5 2 4w 2 5 4 -h4 2 5 6 o0 2 5 8 -ew 2 5 a 34 2 5 c 8 2 7 0 e 2 7 2 -3u 2 7 4 8s 2 7 6 -78 2 7 8 1i 2 7 a e 2 9 0 -a 2 9 2 1g 2 9 4 -20 2 9 6 s 2 9 8 2 3 0 0 4 3 0 2 -18 3 0 4 50 3 0 6 -ak 3 0 8 cs 3 0 a -90 3 0 c 3g 3 0 e -k 3 2 0 -k 3 2 2 8g 3 2 4 -ws 3 2 6 1ko 3 2 8 -1cc 3 2 a hs 3 2 c -4 3 2 e -14 3 4 0 o 3 4 2 -ds 3 4 4 1aw 3 4 6 -1r4 3 4 8 zs 3 4 a -4w 3 4 c -1k 3 6 0 -o 3 6 2 d4 3 6 4 -xs 3 6 6 tc 3 6 8 -6g 3 6 a -1k 3 8 0 k 3 8 2 -6s 3 8 4 as 3 8 6 -3g 3 8 8 -14 3 a 0 -4 3 a 2 o 3 a 4 -k 4 1 0 g 4 1 2 -7c 4 1 4 tc 4 1 6 -1g8 4 1 8 1ao 4 1 a -jc 4 1 c 1s 4 1 e o 4 3 0 -w 4 3 2 n4 4 3 4 -268 4 3 6 2rk 4 3 8 -1b4 4 3 a -1s 4 3 c 5c 4 5 0 w 4 5 2 -ts 4 5 4 280 4 5 6 -1y8 4 5 8 f4 4 5 a 40 4 7 0 -w 4 7 2 lc 4 7 4 -yo 4 7 6 8w 4 7 8 5c 4 9 0 g 4 9 2 -5k 4 9 4 4g 4 9 6 o 5 0 2 w 5 0 4 -4g 5 0 6 8w 5 0 8 -8w 5 0 a 4g 5 0 c -w 5 2 0 g 5 2 2 -kw 5 2 4 21s 5 2 6 -2n4 5 2 8 18w 5 2 a 28 5 2 c -5c 5 4 0 -w 5 4 2 180 5 4 4 -37k 5 4 6 2jk 5 4 8 -80 5 4 a -b4 5 6 0 w 5 6 2 -174 5 6 4 20g 5 6 6 -j4 5 6 8 -b4 5 8 0 -g 5 8 2 jk 5 8 4 -ds 5 8 6 -5c 5 a 2 -w 6 1 2 68 6 1 4 -o0 6 1 6 xs 6 1 8 -jk 6 1 a 2o 6 1 c w 6 3 2 -128 6 3 4 2rk 6 3 6 -1xc 6 3 8 -74 6 3 a f4 6 5 2 1j4 6 5 4 -2m8 6 5 6 n4 6 5 8 g0 6 7 2 -128 6 7 4 n4 6 7 6 f4 6 9 2 68 6 9 4 w 7 2 2 g0 7 2 4 -16o 7 2 6 w0 7 2 a -5c 7 4 2 -18g 7 4 4 1xc 7 4 6 -5c 7 4 8 -jk 7 6 2 18g 7 6 4 -ow 7 6 6 -jk 7 8 2 -g0 7 8 4 -5c 8 3 2 hs 8 3 4 -ow 8 3 6 -3k 8 3 8 ao 8 5 2 -sg 8 5 4 e8 8 5 6 e8 8 7 2 hs 8 7 4 ao 9 4 2 74 9 4 6 -74 9 6 2 -74 9 6 4 -74"⟩
def p075 : Poly := polynomialFromCompact11 p075Payload

def p076Payload : CompactData.Payload := ⟨557, "3v 0 2 0 -1 0 2 2 7 0 2 4 -l 0 2 6 z 0 2 8 -z 0 2 a l 0 2 c -7 0 2 e 1 0 4 0 2 0 4 2 -c 0 4 4 u 0 4 6 -14 0 4 8 u 0 4 a -c 0 4 c 2 0 6 0 -1 0 6 2 5 0 6 4 -a 0 6 6 a 0 6 8 -5 0 6 a 1 1 1 0 -2 1 1 2 a 1 1 4 -i 1 1 @h,4 8 a 1 1 a -i 1 1 c a 1 1 e -2 1 3 0 -4 1 3 2 10 1 3 4 -3c 1 3 6 5k 1 3 8 -50 1 3 a 2c 1 3 c -g 1 5 0 4 1 5 2 -w 1 5 4 2g 1 5 6 -34 1 5 8 1w 1 5 a -g 1 7 0 2 1 7 2 -4 1 7 6 4 1 7 8 -2 2 0 0 4 2 0 2 -o 2 0 4 1o 2 0 6 -28 2 0 8 1o 2 0 a -o 2 0 c 4 2 2 0 -8 2 2 4 3c 2 2 6 -8w 2 2 8 a0 2 2 a -5c 2 2 c 14 2 4 2 2g 2 4 4 -9s 2 4 6 eo 2 4 8 -9s 2 4 a 2g 2 6 0 -8 2 6 2 -g 2 6 4 2o 2 6 6 -34 2 6 8 14 2 8 0 4 2 8 2 -8 2 8 4 4 3 1 0 g 3 1 2 -1k 3 1 4 14 3 1 6 28 3 1 8 -4g 3 1 a 2w 3 1 c -o 3 3 0 -g 3 3 2 -48 3 3 4 lc 3 3 6 -y8 3 3 8 nk 3 3 a -60 3 5 0 g 3 5 2 4o 3 5 4 -go 3 5 6 hk 3 5 8 -60 3 7 0 -g 3 7 2 8 3 7 4 w 3 7 6 -o 4 2 0 g 4 2 2 3k 4 2 4 -io 4 2 6 u8 4 2 8 -kw 4 2 a 5c 4 4 0 -g 4 4 2 -dc 4 4 4 16o 4 4 6 -17k 4 4 8 eo 4 6 0 g 4 6 2 4g 4 6 4 -a8 4 6 6 5c 5 1 2 -w 5 1 4 3k 5 1 6 -5c 5 1 8 3k 5 1 a -w 5 3 2 g0 5 3 4 -1c0 5 3 6 1c0 5 3 8 -g0 5 5 2 -g0 5 5 4 w0 5 5 6 -g0 5 7 2 w 5 7 4 -w 6 2 2 -5c 6 2 4 g0 6 2 6 -g0 6 2 8 5c 6 4 2 lc 6 4 4 -16o 6 4 6 lc 6 6 2 -5c 6 6 4 5c 7 3 2 -ao 7 3 4 lc 7 3 6 -ao 7 5 2 ao 7 5 4 -ao 8 4 2 -74 8 4 4 74"⟩
def p076 : Poly := polynomialFromCompact11 p076Payload

def p077Payload : CompactData.Payload := ⟨561, "3w 0 3 0 4 0 3 2 -o 0 3 4 1o 0 3 6 -28 0 3 8 1o 0 3 a -o 0 3 c 4 0 5 0 -4 0 5 2 g 0 5 4 -k 0 5 8 k 0 5 a -g 0 5 c 4 0 7 0 4 0 7 2 -g 0 7 4 o 0 7 6 -g 0 7 8 4 1 2 0 -g 1 2 2 2o 1 2 4 -6o 1 2 6 8w 1 2 8 -6o 1 2 a 2o 1 2 c -g 1 4 0 14 1 4 2 -4w 1 4 4 7s 1 4 6 -4g 1 4 8 -14 1 4 a 28 1 4 c -o 1 6 0 -14 1 6 2 3s 1 6 4 -40 1 6 6 g 1 6 8 1k 1 6 a -o 1 8 0 g 1 8 2 -1c 1 8 4 1c 1 8 6 -g 2 1 0 g 2 1 2 -2o 2 1 4 6o 2 1 6 -8w 2 1 8 6o 2 1 a -2o 2 1 c g 2 3 0 -28 2 3 2 bk 2 3 4 -mo 2 3 6 jk 2 3 8 -4w 2 3 a -2o 2 3 c 1c 2 5 0 3k 2 5 2 -cw 2 5 4 cg 2 5 6 4g 2 5 8 -cg 2 5 a 4w 2 7 0 -28 2 7 2 74 2 7 4 -68 2 7 8 1c 2 9 0 g 2 9 2 -w 2 9 4 g 3 2 0 1s 3 2 2 -bk 3 2 4 rk 3 2 6 -u8 3 2 8 e8 3 2 a -w 3 2 c -w 3 4 0 -4g 3 4 2 n4 3 4 4 -u8 3 4 6 -3k 3 4 8 rk 3 4 a -cg 3 6 0 4g 3 6 2 -io 3 6 4 bk 3 6 6 f4 3 6 8 -cg 3 8 0 -1s 3 8 2 68 3 8 4 -3k 3 8 6 -w 4 1 2 1s 4 1 4 -74 4 1 6 ao 4 1 8 -74 4 1 a 1s 4 3 0 1s 4 3 2 -n4 4 3 4 1a8 4 3 6 -hs 4 3 8 -jk 4 3 a cg 4 5 0 -3k 4 5 2 w0 4 5 4 -e8 4 5 6 -1hc 4 5 8 134 4 7 0 1s 4 7 2 -jk 4 7 4 5c 4 7 6 cg 4 9 2 1s 5 2 2 ao 5 2 4 -sg 5 2 6 lc 5 2 a -3k 5 4 2 -zk 5 4 4 lc 5 4 6 1s0 5 4 8 -1ds 5 6 2 zk 5 6 4 e8 5 6 6 -1ds 5 8 2 -ao 5 8 4 -3k 6 3 2 lc 6 3 4 -lc 6 3 6 -lc 6 3 8 lc 6 5 2 -zk 6 5 4 -16o 6 5 6 268 6 7 2 lc 6 7 4 lc 7 4 2 e8 7 4 4 sg 7 4 6 -16o 7 6 2 -e8 7 6 4 -16o 8 5 4 sg"⟩
def p077 : Poly := polynomialFromCompact11 p077Payload

def p078Payload : CompactData.Payload := ⟨993, "6w 0 1 0 -1 0 1 2 8 0 1 4 -s 0 1 6 1k 0 1 8 -1y 0 1 a 1k 0 1 c -s 0 1 e 8 0 1 g -1 0 3 0 4 0 3 2 -o 0 3 4 1o 0 3 6 -28 0 3 8 1o 0 3 a -o 0 3 c 4 0 5 0 -6 0 5 2 s 0 5 4 -1e 0 5 6 14 0 5 8 -a 0 5 a -4 0 5 c 2 0 7 0 4 0 7 2 -g 0 7 4 o 0 7 6 -g 0 7 8 4 0 9 0 -1 0 9 2 4 0 9 4 -6 0 9 6 4 0 9 8 -1 1 0 0 2 1 0 2 -g 1 0 4 1k 1 0 6 -34 1 0 8 3w 1 0 a -34 1 0 c 1k 1 0 e -g 1 0 g 2 1 2 0 -9 1 2 2 1i 1 2 4 -3q 1 2 6 4u 1 2 8 -3c 1 2 a y 1 2 c 6 1 2 e -6 1 2 g 1 1 4 0 p 1 4 2 -33 1 4 4 51 1 4 6 -37 1 4 8 -5 1 4 a z 1 4 c -9 1 4 e -1 1 6 0 -p 1 6 2 2e 1 6 4 -2n 1 6 6 k 1 6 8 p 1 6 a -a 1 6 c -1 1 8 0 9 1 8 2 -r 1 8 4 q 1 8 6 -6 1 8 8 -3 1 8 a 1 1 a 0 -2 1 a 2 6 1 a 4 -6 1 a 6 2 2 1 0 a 2 1 2 -1w 2 1 4 5g 2 1 6 -8k 2 1 8 7s 2 1 a -3w 2 1 c s 2 1 e 4 2 1 g -2 2 3 0 -16 2 3 2 4a 2 3 4 -3u 2 3 6 -46 2 3 8 aa 2 3 a -76 2 3 c 1u 2 3 e -2 2 5 0 1s 2 5 2 -54 2 5 4 2w 2 5 6 40 2 5 8 -4w 2 5 a 14 2 5 c 8 2 7 0 -16 2 7 2 1y 2 7 4 18 2 7 6 -3o 2 7 8 1q 2 7 a -2 2 9 0 a 2 9 2 -s 2 9 4 o 2 9 6 -4 2 9 8 -2 3 0 0 -4 3 0 2 s 3 0 4 -2c 3 0 6 3w 3 0 8 -3w 3 0 a 2c 3 0 c -s 3 0 e 4 3 2 0 s 3 2 2 -20 3 2 4 -24 3 2 6 dc 3 2 8 -jg 3 2 a d4 3 2 c -44 3 2 e g 3 4 0 -2g 3 4 2 34 3 4 4 bs 3 4 6 -tc 3 4 8 mw 3 4 a -5s 3 4 c -8 3 6 0 2g 3 6 2 -o 3 6 4 -cg 3 6 6 gw 3 6 8 -60 3 6 a -8 3 8 0 -s 3 8 2 -c 3 8 4 3g 3 8 6 -2s 3 8 8 g 3 a 0 4 3 a 2 -8 3 a 4 4 4 1 0 -g 4 1 2 1k 4 1 4 -w 4 1 6 -3c 4 1 8 6o 4 1 a -54 4 1 c 1s 4 1 e -8 4 3 0 1s 4 3 2 4g 4 3 4 -11c 4 3 6 1xc 4 3 8 -1j4 4 3 a io 4 3 c -1s 4 5 0 -2o 4 5 2 -6o 4 5 4 zk 4 5 6 -140 4 5 8 dc 4 5 a g 4 7 0 1s 4 7 2 80 4 7 4 -n4 4 7 6 f4 4 7 8 -1s 4 9 0 -g 4 9 2 -8 4 9 4 w 4 9 6 -8 5 2 0 -g 5 2 2 -5s 5 2 4 u8 5 2 6 -1i8 5 2 8 19s 5 2 a -i8 5 2 c 2o 5 4 0 1s 5 4 2 i8 5 4 4 -1xc 5 4 6 28w 5 4 8 -zk 5 4 a 40 5 6 0 -1s 5 6 2 -k0 5 6 4 1dc 5 6 6 -vk 5 6 8 40 5 8 0 g 5 8 2 74 5 8 4 -a8 5 8 6 2o 6 1 2 w 6 1 4 -4g 6 1 6 8w 6 1 8 -8w 6 1 a 4g 6 1 c -w 6 3 2 -kg 6 3 4 1z4 6 3 6 -2io 6 3 8 1ds 6 3 a -9s 6 5 2 qo 6 5 4 -1q8 6 5 6 18g 6 5 8 -8w 6 7 2 -kg 6 7 4 u8 6 7 6 -9s 6 9 2 w 6 9 4 -w 7 2 2 5c 7 2 4 -lc 7 2 6 w0 7 2 8 -lc 7 2 a 5c 7 4 2 -n4 7 4 4 1q8 7 4 6 -1j4 7 4 8 g0 7 6 2 n4 7 6 4 -134 7 6 6 g0 7 8 2 -5c 7 8 4 5c 8 3 2 ao 8 3 4 -w0 8 3 6 w0 8 3 8 -ao 8 5 2 -e8 8 5 4 sg 8 5 6 -e8 8 7 2 ao 8 7 4 -ao 9 4 2 74 9 4 4 -e8 9 4 6 74 9 6 2 -74 9 6 4 74"⟩
def p078 : Poly := polynomialFromCompact11 p078Payload

def p079Payload : CompactData.Payload := ⟨553, "3u 0 2 0 1 0 2 2 -7 0 2 4 l 0 2 6 -z 0 2 8 z 0 2 a -l 0 2 c 7 0 2 e -1 0 6 0 1 0 6 2 -5 0 6 4 a 0 6 6 -a 0 6 8 5 0 6 a -1 1 1 0 2 1 1 2 -a 1 1 4 i 1 1 6 -a 1 1 8 -a 1 1 a i 1 1 c -a 1 1 e 2 1 3 0 -8 1 3 2 10 1 3 4 -1o 1 3 6 14 1 3 a -c 1 3 c 4 1 5 0 8 1 5 2 -s 1 5 4 w 1 5 6 -8 1 5 8 -8 1 5 a 4 1 7 0 -2 1 7 2 4 1 7 6 -4 1 7 8 2 2 0 0 -4 2 0 2 o 2 0 4 -1o 2 0 6 28 2 0 8 -1o 2 0 a o 2 0 c -4 2 2 0 g 2 2 2 -2o 2 2 4 5s 2 2 6 -5c 2 2 8 1c 2 2 a w 2 2 c -g 2 4 0 -14 2 4 2 5s 2 4 4 -a8 2 4 6 74 2 4 8 -14 2 4 a -g 2 6 0 g 2 6 2 -1s 2 6 4 1s 2 6 8 -g 2 8 0 -4 2 8 @2,4 4 -4 3 1 0 -g 3 1 2 3s 3 1 4 -ag 3 1 6 cw 3 1 8 -74 3 1 a 14 3 1 c 8 3 3 0 1c 3 3 2 -c8 3 3 4 qo 3 3 6 -k0 3 3 8 28 3 3 a 20 3 5 0 -1c 3 5 2 aw 3 5 4 -fs 3 5 6 48 3 5 8 20 3 7 0 g 3 7 2 -2g 3 7 4 1s 3 7 6 8 4 0 2 -w 4 0 4 3k 4 0 6 -5c 4 0 8 3k 4 0 a -w 4 2 0 -g 4 2 2 dc 4 2 4 -yo 4 2 6 sg 4 2 8 -40 4 2 a -2o 4 4 0 1c 4 4 2 -rk 4 4 4 18g 4 4 6 -bk 4 4 8 -6o 4 6 0 -g 4 6 2 cg 4 6 4 -9c 4 6 6 -2o 4 8 2 -w 5 1 2 -68 5 1 4 hs 5 1 6 -g0 5 1 8 3k 5 1 a w 5 3 2 w0 5 3 4 -1hc 5 3 6 ao 5 3 8 ao 5 5 2 -w0 5 5 4 lc 5 5 6 ao 5 7 2 68 5 7 4 w 6 2 2 -g0 6 2 4 qo 6 2 6 -5c 6 2 8 -5c 6 4 2 134 6 4 4 -lc 6 4 6 -hs 6 6 2 -g0 6 6 4 -5c 7 3 2 -hs 7 3 4 74 7 3 6 ao 7 5 2 hs 7 5 4 ao 8 4 2 -74 8 4 4 -74"⟩
def p079 : Poly := polynomialFromCompact11 p079Payload

def p080Payload : CompactData.Payload := ⟨773, "5d 0 3 0 -4 0 3 2 o 0 3 4 -1o 0 3 6 28 0 3 8 -1o 0 3 a o 0 3 c -4 0 5 0 4 0 5 2 -g 0 5 4 k 0 5 8 -k 0 5 a g 0 5 c -4 0 7 0 -4 0 7 2 g 0 7 4 -o 0 7 6 g 0 7 8 -4 1 2 0 g 1 2 2 -2o 1 2 4 6o 1 2 6 -8w 1 2 8 6o 1 2 a -2o 1 2 c g 1 4 0 -14 1 4 2 4w 1 4 4 -7s 1 4 6 4g 1 4 8 14 1 4 a -28 1 4 c o 1 6 0 14 1 6 2 -3s 1 6 4 40 1 6 6 -g 1 6 8 -1k 1 6 a o 1 8 0 -g 1 8 2 1c 1 8 4 -1c 1 8 6 g 2 1 0 -g 2 1 2 2o 2 1 4 -6o 2 1 6 8w 2 1 8 -6o 2 1 a 2o 2 1 c -g 2 3 0 2c 2 3 2 -c8 2 3 4 oc 2 3 6 -ls 2 3 8 6k 2 3 a 20 2 3 c -18 2 5 0 -3o 2 5 2 dc 2 5 4 -d0 2 5 6 -4g 2 5 8 d0 2 5 a -5c 2 5 c 4 2 7 0 2c 2 7 2 -7k 2 7 4 6w 2 7 6 -g 2 7 8 -18 2 9 0 -g 2 9 2 w 2 9 4 -g 3 2 0 -28 3 2 2 e8 3 2 4 -y8 3 2 6 134 3 2 8 -kw 3 2 a 3k 3 2 c g 3 4 0 5k 3 4 2 -s0 3 4 4 120 3 4 6 -w 3 4 8 -so 3 4 a eo 3 4 c -o 3 6 0 -5k 3 6 2 mg 3 6 4 -fk 3 6 6 -eo 3 6 8 e0 3 6 a -o 3 8 0 28 3 8 2 -7k 3 8 4 4w 3 8 6 g 4 1 0 g 4 1 2 -4g 4 1 4 ds 4 1 6 -jk 4 1 8 ds 4 1 a -4g 4 1 c g 4 3 0 -40 4 3 2 yo 4 3 4 -1ww 4 3 6 11c 4 3 8 eo 4 3 a -f4 4 3 c 1c 4 5 0 74 4 5 2 -18w 4 5 4 qo 4 5 6 1ls 4 5 8 -1fk 4 5 a 4w 4 7 0 -40 4 7 2 qo 4 7 4 -bk 4 7 6 -cg 4 7 8 1c 4 9 0 g 4 9 2 -2o 4 9 4 g 5 2 0 1s 5 2 2 -m8 5 2 4 1k0 5 2 6 -1fk 5 2 8 e8 5 2 a 2o 5 2 c -w 5 4 0 -4g 5 4 2 1mo 5 4 4 -1fk 5 4 6 -1vk 5 4 8 25c 5 4 a -cg 5 6 0 4g 5 6 2 -1i8 5 6 4 -2o 5 6 6 1sw 5 6 8 -cg 5 8 0 -1s 5 8 2 gw 5 8 6 -w 6 1 2 1s 6 1 4 -74 6 1 6 ao 6 1 8 -74 6 1 a 1s 6 3 0 1s 6 3 2 -18g 6 3 4 1vk 6 3 6 3k 6 3 8 -14w 6 3 a cg 6 5 0 -3k 6 5 2 1vk 6 5 4 sg 6 5 6 -3nk 6 5 8 134 6 7 0 1s 6 7 2 -14w 6 7 4 -g0 6 7 6 cg 6 9 2 1s 7 2 2 ao 7 2 4 -sg 7 2 6 lc 7 2 a -3k 7 4 2 -1ds 7 4 4 -74 7 4 6 2yo 7 4 8 -1ds 7 6 2 1ds 7 6 4 1kw 7 6 6 -1ds 7 8 2 -ao 7 8 4 -3k 8 3 2 lc 8 3 4 -lc 8 3 6 -lc 8 3 8 lc 8 5 2 -zk 8 5 4 -1z4 8 5 6 268 8 7 2 lc 8 7 4 lc 9 4 2 e8 9 4 4 sg 9 4 6 -16o 9 6 2 -e8 9 6 4 -16o a 5 4 sg"⟩
def p080 : Poly := polynomialFromCompact11 p080Payload

def p081Payload : CompactData.Payload := ⟨993, "6w 0 1 @2,4 2 -8 0 1 4 s 0 1 6 -1k 0 1 8 1y 0 1 a -1k 0 1 c s 0 1 e -8 0 1 g 1 0 3 0 -4 0 3 2 o 0 3 4 -1o 0 3 6 28 0 3 8 -1o 0 3 a o 0 3 c -4 0 5 0 6 0 5 2 -s 0 5 4 1e 0 5 6 -14 0 5 8 a 0 5 a 4 0 5 c -2 0 7 0 -4 0 7 2 g 0 7 4 -o 0 7 6 g 0 7 8 -4 0 9 0 1 0 9 2 -4 0 9 4 6 0 9 6 -4 0 9 8 1 1 0 0 -2 1 0 2 g 1 0 4 -1k 1 0 6 34 1 0 8 -3w 1 0 a 34 1 0 c -1k 1 0 e g 1 0 g -2 1 2 0 9 1 2 2 -1i 1 2 4 3q 1 2 6 -4u 1 2 8 3c 1 2 a -y 1 2 c -6 1 2 e 6 1 2 g -1 1 4 0 -p 1 4 2 33 1 4 4 -51 1 4 6 37 1 4 8 5 1 4 a -z 1 4 c 9 1 4 e 1 1 6 0 p 1 6 2 -2e 1 6 4 2n 1 6 6 -k 1 6 8 -p 1 6 a a 1 6 c 1 1 8 0 -9 1 8 2 r 1 8 4 -q 1 8 6 6 1 8 8 3 1 8 a -1 1 a 0 2 1 a 2 -6 1 a 4 6 1 a 6 -2 2 1 0 -a 2 1 2 1w 2 1 4 -5g 2 1 6 8k 2 1 8 -7s 2 1 a 3w 2 1 c -s 2 1 e -4 2 1 g 2 2 3 0 16 2 3 2 -4a 2 3 4 3u 2 3 6 46 2 3 8 -aa 2 3 a 76 2 3 c -1u 2 3 e 2 2 5 0 -1s 2 5 2 54 2 5 4 -2w 2 5 6 -40 2 5 8 4w 2 5 a -14 2 5 c -8 2 7 0 16 2 7 2 -1y 2 7 4 -18 2 7 6 3o 2 7 8 -1q 2 7 a 2 2 9 0 -a 2 9 2 s 2 9 4 -o 2 9 6 4 2 9 8 2 3 0 0 4 3 0 2 -s 3 0 4 2c 3 0 6 -3w 3 0 8 3w 3 0 a -2c 3 0 c s 3 0 e -4 3 2 0 -s 3 2 2 20 3 2 4 24 3 2 6 -dc 3 2 8 jg 3 2 a -d4 3 2 c 44 3 2 e -g 3 4 0 2g 3 4 2 -34 3 4 4 -bs 3 4 6 tc 3 4 8 -mw 3 4 a 5s 3 4 c 8 3 6 0 -2g 3 6 2 o 3 6 4 cg 3 6 6 -gw 3 6 8 60 3 6 a 8 3 8 0 s 3 8 2 c 3 8 4 -3g 3 8 6 2s 3 8 8 -g 3 a 0 -4 3 a 2 8 3 a 4 -4 4 1 0 g 4 1 2 -1k 4 1 4 w 4 1 6 3c 4 1 8 -6o 4 1 a 54 4 1 c -1s 4 1 e 8 4 3 0 -1s 4 3 2 -4g 4 3 4 11c 4 3 6 -1xc 4 3 8 1j4 4 3 a -io 4 3 c 1s 4 5 0 2o 4 5 2 6o 4 5 4 -zk 4 5 6 140 4 5 8 -dc 4 5 a -g 4 7 0 -1s 4 7 2 -80 4 7 4 n4 4 7 6 -f4 4 7 8 1s 4 9 0 g 4 9 2 8 4 9 4 -w 4 9 6 8 5 2 0 g 5 2 2 5s 5 2 4 -u8 5 2 6 1i8 5 2 8 -19s 5 2 a i8 5 2 c -2o 5 4 0 -1s 5 4 2 -i8 5 4 4 1xc 5 4 6 -28w 5 4 8 zk 5 4 a -40 5 6 0 1s 5 6 2 k0 5 6 4 -1dc 5 6 6 vk 5 6 8 -40 5 8 0 -g 5 8 2 -74 5 8 4 a8 5 8 6 -2o 6 1 2 -w 6 1 4 4g 6 1 6 -8w 6 1 8 8w 6 1 a -4g 6 1 c w 6 3 2 kg 6 3 4 -1z4 6 3 6 2io 6 3 8 -1ds 6 3 a 9s 6 5 2 -qo 6 5 4 1q8 6 5 6 -18g 6 5 8 8w 6 7 2 kg 6 7 4 -u8 6 7 6 9s 6 9 2 -w 6 9 4 w 7 2 2 -5c 7 2 4 lc 7 2 6 -w0 7 2 8 lc 7 2 a -5c 7 4 2 n4 7 4 4 -1q8 7 4 6 1j4 7 4 8 -g0 7 6 2 -n4 7 6 4 134 7 6 6 -g0 7 8 2 5c 7 8 4 -5c 8 3 2 -ao 8 3 4 w0 8 3 6 -w0 8 3 8 ao 8 5 2 e8 8 5 4 -sg 8 5 6 e8 8 7 2 -ao 8 7 4 ao 9 4 2 -74 9 4 4 e8 9 4 6 -74 9 6 2 74 9 6 4 -74"⟩
def p081 : Poly := polynomialFromCompact11 p081Payload

def p082Payload : CompactData.Payload := ⟨553, "3u 0 2 0 -1 0 2 2 7 0 2 4 -l 0 2 6 z 0 2 8 -z 0 2 a l 0 2 c -7 0 2 e 1 0 6 0 -1 0 6 2 5 0 6 4 -a 0 6 6 a 0 6 8 -5 0 6 a 1 1 1 0 -2 1 1 2 a 1 1 4 -i 1 1 @h,4 8 a 1 1 a -i 1 1 c a 1 1 e -2 1 3 0 8 1 3 2 -10 1 3 4 1o 1 3 6 -14 1 3 a c 1 3 c -4 1 5 0 -8 1 5 2 s 1 5 4 -w 1 5 6 8 1 5 8 8 1 5 a -4 1 7 0 2 1 7 2 -4 1 7 6 4 1 7 8 -2 2 0 0 4 2 0 2 -o 2 0 4 1o 2 0 6 -28 2 0 8 1o 2 0 a -o 2 0 c 4 2 2 0 -g 2 2 2 2o 2 2 4 -5s 2 2 6 5c 2 2 8 -1c 2 2 a -w 2 2 c g 2 4 0 14 2 4 2 -5s 2 4 4 a8 2 4 6 -74 2 4 8 14 2 4 a g 2 6 0 -g 2 6 2 1s 2 6 4 -1s 2 6 8 g 2 8 0 4 2 8 2 -8 2 8 4 4 3 1 0 g 3 1 2 -3s 3 1 4 ag 3 1 6 -cw 3 1 8 74 3 1 a -14 3 1 c -8 3 3 0 -1c 3 3 2 c8 3 3 4 -qo 3 3 6 k0 3 3 8 -28 3 3 a -20 3 5 0 1c 3 5 2 -aw 3 5 4 fs 3 5 6 -48 3 5 8 -20 3 7 0 -g 3 7 2 2g 3 7 4 -1s 3 7 6 -8 4 0 2 w 4 0 4 -3k 4 0 6 5c 4 0 8 -3k 4 0 a w 4 2 0 g 4 2 2 -dc 4 2 4 yo 4 2 6 -sg 4 2 8 40 4 2 a 2o 4 4 0 -1c 4 4 2 rk 4 4 4 -18g 4 4 6 bk 4 4 8 6o 4 6 0 g 4 6 2 -cg 4 6 4 9c 4 6 6 2o 4 8 2 w 5 1 2 68 5 1 4 -hs 5 1 6 g0 5 1 8 -3k 5 1 a -w 5 3 2 -w0 5 3 4 1hc 5 3 6 -ao 5 3 8 -ao 5 5 2 w0 5 5 4 -lc 5 5 6 -ao 5 7 2 -68 5 7 4 -w 6 2 2 g0 6 2 4 -qo 6 2 6 5c 6 2 8 5c 6 4 2 -134 6 4 4 lc 6 4 6 hs 6 6 2 g0 6 6 4 5c 7 3 2 hs 7 3 4 -74 7 3 6 -ao 7 5 2 -hs 7 5 4 -ao 8 4 2 74 8 4 4 74"⟩
def p082 : Poly := polynomialFromCompact11 p082Payload

def p083Payload : CompactData.Payload := ⟨993, "6w 0 1 @2,4 2 -8 0 1 4 s 0 1 6 -1k 0 1 8 1y 0 1 a -1k 0 1 c s 0 1 e -8 0 1 g 1 0 3 0 -3 0 3 2 j 0 3 4 -1f 0 3 6 23 0 3 8 -1t 0 3 a x 0 3 c -9 0 3 e 1 0 5 0 4 0 5 2 -k 0 5 4 14 0 5 6 -14 0 5 8 k 0 5 a -4 0 7 0 -3 0 7 2 d 0 7 4 -m 0 7 6 i 0 7 8 -7 0 7 a 1 0 9 0 1 0 9 2 -4 0 9 4 6 0 9 6 -4 0 9 8 1 1 0 0 -2 1 0 2 g 1 0 4 -1k 1 0 6 34 1 0 8 -3w 1 0 a 34 1 0 c -1k 1 0 e g 1 0 g -2 1 2 0 7 1 2 2 -1c 1 2 4 3w 1 2 6 -68 1 2 8 5u 1 2 a -34 1 2 c s 1 2 g -1 1 4 0 -e 1 4 2 24 1 4 4 -4q 1 4 6 5k 1 4 8 -3m 1 4 a 18 1 4 c -6 1 6 0 e 1 6 2 -1q 1 6 4 30 1 6 6 -2k 1 6 8 12 1 6 a -6 1 8 0 -7 1 8 2 r 1 8 4 -12 1 8 6 m 1 8 8 -3 1 8 a -1 1 a 0 2 1 a 2 -6 1 a 4 6 1 a 6 -2 2 1 0 -a 2 1 2 28 2 1 4 -7g 2 1 6 dk 2 1 8 -eg 2 1 a 8w 2 1 c -2s 2 1 e 8 2 1 g 2 2 3 0 s 2 3 2 -4g 2 3 4 ac 2 3 6 -c8 2 3 8 78 2 3 a -1c 2 3 c -k 2 3 e 8 2 5 0 -10 2 5 2 50 2 5 4 -a0 2 5 6 a0 2 5 8 -50 2 5 a 10 2 7 0 s 2 7 2 -2w 2 7 4 3s 2 7 6 -1s 2 7 8 -4 2 7 a 8 2 9 0 -a 2 9 2 14 2 9 4 -1c 2 9 6 g 2 9 8 2 3 0 0 4 3 0 2 -10 3 0 4 3o 3 0 6 -78 3 0 8 8c 3 0 a -5o 3 0 c 24 3 0 e -c 3 2 0 -o 3 2 2 58 3 2 4 -fc 3 2 6 lo 3 2 8 -eg 3 2 a 2c 3 2 c 20 3 2 e -s 3 4 0 1k 3 4 2 -8g 3 4 4 hk 3 4 6 -gw 3 4 8 6g 3 4 a g 3 4 c -o 3 6 0 -1k 3 6 2 6w 3 6 4 -ao 3 6 6 68 3 6 8 -8 3 6 a -o 3 8 0 o 3 8 2 -38 3 8 4 3o 3 8 6 -c 3 8 8 -s 3 a 0 -4 3 a 2 g 3 a 4 -c 4 1 0 g 4 1 2 -4g 4 1 4 f4 4 1 6 -og 4 1 8 k0 4 1 a -74 4 1 e g 4 3 0 -1c 4 3 2 9c 4 3 4 -kg 4 3 6 f4 4 3 8 40 4 3 a -a8 4 3 c 3k 4 5 0 1s 4 5 2 -bk 4 5 4 m8 4 5 6 -f4 4 5 8 w 4 5 a 1s 4 7 0 -1c 4 7 2 6o 4 7 4 -5s 4 7 6 -34 4 7 8 3k 4 9 0 g 4 9 2 -2o 4 9 4 1s 4 9 6 g 5 0 2 g 5 0 4 -28 5 0 6 4g 5 0 8 -4g 5 0 a 28 5 0 c -g 5 2 0 g 5 2 2 -7k 5 2 4 ls 5 2 6 -kg 5 2 8 -g 5 2 a a8 5 2 c -40 5 4 0 -1c 5 4 2 cw 5 4 4 -n4 5 4 6 5c 5 4 8 ds 5 4 a -7k 5 6 0 1c 5 6 2 -bk 5 6 4 bk 5 6 6 68 5 6 8 -7k 5 8 0 -g 5 8 2 68 5 8 4 -1s 5 8 6 -40 5 a 2 -g 6 1 2 2o 6 1 4 -9s 6 1 6 cg 6 1 8 -5c 6 1 a -w 6 1 c w 6 3 2 -8w 6 3 4 e8 6 3 6 ao 6 3 8 -sg 6 3 a cg 6 5 2 e8 6 5 4 -g0 6 5 6 -ao 6 5 8 cg 6 7 2 -8w 6 7 4 -3k 6 7 6 cg 6 9 2 2o 6 9 4 w 7 2 2 5c 7 2 4 -ao 7 2 8 ao 7 2 a -5c 7 4 2 -ao 7 4 4 3k 7 4 6 ow 7 4 8 -hs 7 6 2 ao 7 6 4 74 7 6 6 -hs 7 8 2 -5c 7 8 4 -5c 8 3 2 3k 8 3 4 3k 8 3 6 -hs 8 3 8 ao 8 5 2 -74 8 5 4 -74 8 5 6 e8 8 7 2 3k 8 7 4 ao 9 4 4 74 9 4 6 -74 9 6 4 -74"⟩
def p083 : Poly := polynomialFromCompact11 p083Payload

def p084Payload : CompactData.Payload := ⟨577, "40 0 2 0 -1 0 2 2 7 0 2 4 -l 0 2 6 z 0 2 8 -z 0 2 a l 0 2 c -7 0 2 e 1 0 4 0 1 0 4 2 -6 0 4 4 f 0 4 6 -k 0 4 8 f 0 4 a -6 0 4 c 1 0 6 0 -1 0 6 2 5 0 6 4 -a 0 6 6 a 0 6 8 -5 0 6 a 1 1 1 0 -2 1 1 2 a 1 1 4 -i 1 1 @h,4 8 a 1 1 a -i 1 1 c a 1 1 e -2 1 3 0 2 1 3 4 -u 1 3 6 28 1 3 8 -2i 1 3 a 1c 1 3 c -a 1 5 0 -2 1 5 2 -2 1 5 4 s 1 5 6 -1g 1 5 8 12 1 5 a -a 1 7 0 2 1 7 2 -4 1 7 6 4 1 7 8 -2 2 0 0 4 2 0 2 -o 2 0 4 1o 2 0 6 -28 2 0 8 1o 2 0 a -o 2 0 c 4 2 2 0 -c 2 2 2 1c 2 2 4 -18 2 2 6 -1s 2 2 8 4c 2 2 a -34 2 2 c s 2 4 0 k 2 4 2 -1o 2 4 4 8 2 4 6 3s 2 4 8 -4c 2 4 a 1g 2 6 0 -c 2 6 2 o 2 6 4 g 2 6 6 -1k 2 6 8 s 2 8 0 4 2 8 2 -8 2 8 4 4 3 1 0 g 3 1 2 -2o 3 1 4 5s 3 1 6 -5c 3 1 8 1c 3 1 a w 3 1 c -g 3 3 0 -w 3 3 2 40 3 3 4 -2o 3 3 6 -74 3 3 8 ao 3 3 a -40 3 5 0 w 3 5 2 -34 3 5 4 -g 3 5 6 6o 3 5 8 -40 3 7 0 -g 3 7 2 1c 3 7 4 -g 3 7 6 -g 4 0 2 g 4 0 4 -1s 4 0 6 2o 4 0 8 -1s 4 0 a g 4 2 0 g 4 2 2 -4w 4 2 4 80 4 2 6 w 4 2 8 -8g 4 2 a 40 4 4 0 -w 4 4 2 74 4 4 4 -w 4 4 6 -g0 4 4 8 ao 4 6 0 g 4 6 2 -40 4 6 4 -g 4 6 6 40 4 8 2 g 5 1 2 2o 5 1 4 -74 5 1 6 5c 5 1 a -w 5 3 2 -80 5 3 4 2o 5 3 6 io 5 3 8 -dc 5 5 2 80 5 5 4 5c 5 5 6 -dc 5 7 2 -2o 5 7 4 -w 6 2 2 5c 6 2 4 -5c 6 2 6 -5c 6 2 8 5c 6 4 2 -8w 6 4 4 -ao 6 4 6 jk 6 6 2 5c 6 6 4 5c 7 3 2 3k 7 3 4 74 7 3 6 -ao 7 5 2 -3k 7 5 4 -ao 8 4 4 74"⟩
def p084 : Poly := polynomialFromCompact11 p084Payload

def p085Payload : CompactData.Payload := ⟨561, "3w 0 3 0 8 0 3 2 -1c 0 3 4 3c 0 3 6 -4g 0 3 8 3c 0 3 a -1c 0 3 c 8 0 5 0 -8 0 5 2 w 0 5 4 -14 0 5 8 14 0 5 a -w 0 5 c 8 0 7 0 8 0 7 2 -w 0 7 4 1c 0 7 6 -w 0 7 8 8 1 2 0 -w 1 2 2 5c 1 2 4 -dc 1 2 6 hs 1 2 8 -dc 1 2 a 5c 1 2 c -w 1 4 0 28 1 4 2 -9s 1 4 4 fk 1 4 6 -8w 1 4 8 -28 1 4 a 4g 1 4 c -1c 1 6 0 -28 1 6 2 7k 1 6 4 -80 1 6 6 w 1 6 8 34 1 6 a -1c 1 8 0 w 1 8 2 -2o 1 8 4 2o 1 8 6 -w 2 1 0 w 2 1 2 -5c 2 1 4 dc 2 1 6 -hs 2 1 8 dc 2 1 a -5c 2 1 c w 2 3 0 -4g 2 3 2 n4 2 3 4 -19c 2 3 6 134 2 3 8 -9s 2 3 a -5c 2 3 c 2o 2 5 0 74 2 5 2 -ps 2 5 4 ow 2 5 6 8w 2 5 8 -ow 2 5 a 9s 2 7 0 -4g 2 7 2 e8 2 7 4 -cg 2 7 8 2o 2 9 0 w 2 9 2 -1s 2 9 4 w 3 2 0 3k 3 2 2 -n4 3 2 4 1j4 3 2 6 -1og 3 2 8 sg 3 2 a -1s 3 2 c -1s 3 4 0 -8w 3 4 2 1a8 3 4 4 -1og 3 4 6 -74 3 4 8 1j4 3 4 a -ow 3 6 0 8w 3 6 2 -11c 3 6 4 n4 3 6 6 u8 3 6 8 -ow 3 8 0 -3k 3 8 2 cg 3 8 4 -74 3 8 6 -1s 4 1 2 3k 4 1 4 -e8 4 1 6 lc 4 1 8 -e8 4 1 a 3k 4 3 0 3k 4 3 2 -1a8 4 3 4 2kg 4 3 6 -zk 4 3 8 -134 4 3 a ow 4 5 0 -74 4 5 2 1s0 4 5 4 -sg 4 5 6 -2yo 4 5 8 268 4 7 0 3k 4 7 2 -134 4 7 4 ao 4 7 6 ow 4 9 2 3k 5 2 2 lc 5 2 4 -1kw 5 2 6 16o 5 2 a -74 5 4 2 -1z4 5 4 4 16o 5 4 6 3k0 5 4 8 -2rk 5 6 2 1z4 5 6 4 sg 5 6 6 -2rk 5 8 2 -lc 5 8 4 -74 6 3 2 16o 6 3 4 -16o 6 3 6 -16o 6 3 8 16o 6 5 2 -1z4 6 5 4 -2dc 6 5 6 4cg 6 7 2 16o 6 7 4 16o 7 4 2 sg 7 4 4 1kw 7 4 6 -2dc 7 6 2 -sg 7 6 4 -2dc 8 5 4 1kw"⟩
def p085 : Poly := polynomialFromCompact11 p085Payload

def p086Payload : CompactData.Payload := ⟨561, "3w 0 3 0 1 0 3 2 -6 0 3 4 f 0 3 6 -k 0 3 8 f 0 3 a -6 0 3 c 1 0 5 0 -1 0 5 2 4 0 5 4 -5 0 5 8 5 0 5 a -4 0 5 c 1 0 7 0 1 0 7 2 -4 0 7 4 6 0 7 6 -4 0 7 8 1 1 2 0 -4 1 2 2 o 1 2 4 -1o 1 2 6 28 1 2 8 -1o 1 2 a o 1 2 c -4 1 4 0 a 1 4 2 -18 1 4 4 1y 1 4 6 -14 1 4 8 -a 1 4 a k 1 4 c -6 1 6 0 -a 1 6 2 y 1 6 4 -10 1 6 6 4 1 6 8 e 1 6 a -6 1 8 0 4 1 8 2 -c 1 8 4 c 1 8 6 -4 2 1 0 4 2 1 2 -o 2 1 4 1o 2 1 6 -28 2 1 8 1o 2 1 a -o 2 1 c 4 2 3 0 -k 2 3 2 2w 2 3 4 -5o 2 3 6 4w 2 3 8 -18 2 3 a -o 2 3 c c 2 5 0 w 2 5 2 -38 2 5 4 34 2 5 6 14 2 5 8 -34 2 5 a 18 2 7 0 -k 2 7 2 1s 2 7 4 -1k 2 7 8 c 2 9 0 4 2 9 2 -8 2 9 4 4 3 2 0 g 3 2 2 -2w 3 2 4 6w 3 2 6 -7k 3 2 8 3k 3 2 a -8 3 2 c -8 3 4 0 -14 3 4 2 5s 3 4 4 -7k 3 4 6 -w 3 4 8 6w 3 4 a -34 3 6 0 14 3 6 2 -4o 3 6 4 2w 3 6 6 3s 3 6 8 -34 3 8 0 -g 3 8 2 1k 3 8 4 -w 3 8 6 -8 4 1 2 g 4 1 4 -1s 4 1 6 2o 4 1 8 -1s 4 1 a g 4 3 0 g 4 3 2 -5s 4 3 4 bk 4 3 6 -4g 4 3 8 -4w 4 3 a 34 4 5 0 -w 4 5 2 80 4 5 4 -3k 4 5 6 -dc 4 5 8 9s 4 7 0 g 4 7 2 -4w 4 7 4 1c 4 7 6 34 4 9 2 g 5 2 2 2o 5 2 4 -74 5 2 6 5c 5 2 a -w 5 4 2 -8w 5 4 4 5c 5 4 6 g0 5 4 8 -cg 5 6 2 8w 5 6 4 3k 5 6 6 -cg 5 8 2 -2o 5 8 4 -w 6 3 2 5c 6 3 4 -5c 6 3 6 -5c 6 3 8 5c 6 5 2 -8w 6 5 4 -ao 6 5 6 jk 6 7 2 5c 6 7 4 5c 7 4 2 3k 7 4 4 74 7 4 6 -ao 7 6 2 -3k 7 6 4 -ao 8 5 4 74"⟩
def p086 : Poly := polynomialFromCompact11 p086Payload

def p087Payload : CompactData.Payload := ⟨993, "6w 0 1 0 -1 0 1 2 8 0 1 4 -s 0 1 6 1k 0 1 8 -1y 0 1 a 1k 0 1 c -s 0 1 e 8 0 1 g -1 0 3 @2,4 2 -j 0 3 4 1f 0 3 6 -23 0 3 8 1t 0 3 a -x 0 3 c 9 0 3 e -1 0 5 0 -4 0 5 2 k 0 5 4 -14 0 5 6 14 0 5 8 -k 0 5 a 4 0 7 0 3 0 7 2 -d 0 7 4 m 0 7 6 -i 0 7 8 7 0 7 a -1 0 9 0 -1 0 9 2 4 0 9 4 -6 0 9 6 4 0 9 8 -1 1 0 0 2 1 0 2 -g 1 0 4 1k 1 0 6 -34 1 0 8 3w 1 0 a -34 1 0 c 1k 1 0 e -g 1 0 g 2 1 2 0 -7 1 2 2 1c 1 2 4 -3w 1 2 6 68 1 2 8 -5u 1 2 a 34 1 2 c -s 1 2 g 1 1 4 0 e 1 4 2 -24 1 4 4 4q 1 4 6 -5k 1 4 8 3m 1 4 a -18 1 4 c 6 1 6 0 -e 1 6 2 1q 1 6 4 -30 1 6 6 2k 1 6 8 -12 1 6 a 6 1 8 0 7 1 8 2 -r 1 8 4 12 1 8 6 -m 1 8 8 3 1 8 a 1 1 a 0 -2 1 a 2 6 1 a 4 -6 1 a 6 2 2 1 0 a 2 1 2 -28 2 1 4 7g 2 1 6 -dk 2 1 8 eg 2 1 a -8w 2 1 c 2s 2 1 e -8 2 1 g -2 2 3 0 -s 2 3 2 4g 2 3 4 -ac 2 3 6 c8 2 3 8 -78 2 3 a 1c 2 3 c k 2 3 e -8 2 5 0 10 2 5 2 -50 2 5 4 a0 2 5 6 -a0 2 5 8 50 2 5 a -10 2 7 0 -s 2 7 2 2w 2 7 4 -3s 2 7 6 1s 2 7 8 4 2 7 a -8 2 9 0 a 2 9 2 -14 2 9 4 1c 2 9 6 -g 2 9 8 -2 3 0 0 -4 3 0 2 10 3 0 4 -3o 3 0 6 78 3 0 8 -8c 3 0 a 5o 3 0 c -24 3 0 e c 3 2 0 o 3 2 2 -58 3 2 4 fc 3 2 6 -lo 3 2 8 eg 3 2 a -2c 3 2 c -20 3 2 e s 3 4 0 -1k 3 4 2 8g 3 4 4 -hk 3 4 6 gw 3 4 8 -6g 3 4 a -g 3 4 c o 3 6 0 1k 3 6 2 -6w 3 6 4 ao 3 6 6 -68 3 6 8 8 3 6 a o 3 8 0 -o 3 8 2 38 3 8 4 -3o 3 8 6 c 3 8 8 s 3 a 0 4 3 a 2 -g 3 a 4 c 4 1 0 -g 4 1 2 4g 4 1 4 -f4 4 1 6 og 4 1 8 -k0 4 1 a 74 4 1 e -g 4 3 0 1c 4 3 2 -9c 4 3 4 kg 4 3 6 -f4 4 3 8 -40 4 3 a a8 4 3 c -3k 4 5 0 -1s 4 5 2 bk 4 5 4 -m8 4 5 6 f4 4 5 8 -w 4 5 a -1s 4 7 0 1c 4 7 2 -6o 4 7 4 5s 4 7 6 34 4 7 8 -3k 4 9 0 -g 4 9 2 2o 4 9 4 -1s 4 9 6 -g 5 0 2 -g 5 0 4 28 5 0 6 -4g 5 0 8 4g 5 0 a -28 5 0 c g 5 2 0 -g 5 2 2 7k 5 2 4 -ls 5 2 6 kg 5 2 8 g 5 2 a -a8 5 2 c 40 5 4 0 1c 5 4 2 -cw 5 4 4 n4 5 4 6 -5c 5 4 8 -ds 5 4 a 7k 5 6 0 -1c 5 6 2 bk 5 6 4 -bk 5 6 6 -68 5 6 8 7k 5 8 0 g 5 8 2 -68 5 8 4 1s 5 8 6 40 5 a 2 g 6 1 2 -2o 6 1 4 9s 6 1 6 -cg 6 1 8 5c 6 1 a w 6 1 c -w 6 3 2 8w 6 3 4 -e8 6 3 6 -ao 6 3 8 sg 6 3 a -cg 6 5 2 -e8 6 5 4 g0 6 5 6 ao 6 5 8 -cg 6 7 2 8w 6 7 4 3k 6 7 6 -cg 6 9 2 -2o 6 9 4 -w 7 2 2 -5c 7 2 4 ao 7 2 8 -ao 7 2 a 5c 7 4 2 ao 7 4 4 -3k 7 4 6 -ow 7 4 8 hs 7 6 2 -ao 7 6 4 -74 7 6 6 hs 7 8 2 5c 7 8 4 5c 8 3 2 -3k 8 3 4 -3k 8 3 6 hs 8 3 8 -ao 8 5 2 74 8 5 4 74 8 5 6 -e8 8 7 2 -3k 8 7 4 -ao 9 4 4 -74 9 4 6 74 9 6 4 74"⟩
def p087 : Poly := polynomialFromCompact11 p087Payload

def p088Payload : CompactData.Payload := ⟨577, "40 0 2 0 1 0 2 2 -7 0 2 4 l 0 2 6 -z 0 2 8 z 0 2 a -l 0 2 c 7 0 2 e -1 0 4 0 -1 0 4 2 6 0 4 4 -f 0 4 6 k 0 4 8 -f 0 4 a 6 0 4 c -1 0 6 0 1 0 6 2 -5 0 6 4 a 0 6 6 -a 0 6 8 5 0 6 a -1 1 1 0 2 1 1 2 -a 1 1 4 i 1 1 6 -a 1 1 8 -a 1 1 a i 1 1 c -a 1 1 e 2 1 3 0 -2 1 3 4 u 1 3 6 -28 1 3 8 2i 1 3 a -1c 1 3 c a 1 5 0 2 1 5 2 2 1 5 4 -s 1 5 6 1g 1 5 8 -12 1 5 a a 1 7 0 -2 1 7 2 4 1 7 6 -4 1 7 8 2 2 0 0 -4 2 0 2 o 2 0 4 -1o 2 0 6 28 2 0 8 -1o 2 0 a o 2 0 c -4 2 2 0 c 2 2 2 -1c 2 2 4 18 2 2 6 1s 2 2 8 -4c 2 2 a 34 2 2 c -s 2 4 0 -k 2 4 2 1o 2 4 4 -8 2 4 6 -3s 2 4 8 4c 2 4 a -1g 2 6 0 c 2 6 2 -o 2 6 4 -g 2 6 6 1k 2 6 8 -s 2 8 0 -4 2 8 @2,4 4 -4 3 1 0 -g 3 1 2 2o 3 1 4 -5s 3 1 6 5c 3 1 8 -1c 3 1 a -w 3 1 c g 3 3 0 w 3 3 2 -40 3 3 4 2o 3 3 6 74 3 3 8 -ao 3 3 a 40 3 5 0 -w 3 5 2 34 3 5 4 g 3 5 6 -6o 3 5 8 40 3 7 0 g 3 7 2 -1c 3 7 4 g 3 7 6 g 4 0 2 -g 4 0 4 1s 4 0 6 -2o 4 0 8 1s 4 0 a -g 4 2 0 -g 4 2 2 4w 4 2 4 -80 4 2 6 -w 4 2 8 8g 4 2 a -40 4 4 0 w 4 4 2 -74 4 4 4 w 4 4 6 g0 4 4 8 -ao 4 6 0 -g 4 6 2 40 4 6 4 g 4 6 6 -40 4 8 2 -g 5 1 2 -2o 5 1 4 74 5 1 6 -5c 5 1 a w 5 3 2 80 5 3 4 -2o 5 3 6 -io 5 3 8 dc 5 5 2 -80 5 5 4 -5c 5 5 6 dc 5 7 2 2o 5 7 4 w 6 2 2 -5c 6 2 4 5c 6 2 6 5c 6 2 8 -5c 6 4 2 8w 6 4 4 ao 6 4 6 -jk 6 6 2 -5c 6 6 4 -5c 7 3 2 -3k 7 3 4 -74 7 3 6 ao 7 5 2 3k 7 5 4 ao 8 4 4 -74"⟩
def p088 : Poly := polynomialFromCompact11 p088Payload

def p089Payload : CompactData.Payload := ⟨1013, "71 0 1 0 -1 0 1 2 8 0 1 4 -s 0 1 6 1k 0 1 8 -1y 0 1 a 1k 0 1 c -s 0 1 e 8 0 1 g -1 0 3 0 4 0 3 2 -o 0 3 4 1o 0 3 6 -28 0 3 8 1o 0 3 a -o 0 3 c 4 0 5 0 -5 0 5 2 n 0 5 4 -15 0 5 6 z 0 5 8 -f 0 5 a 5 0 5 c -3 0 5 e 1 0 7 0 4 0 7 2 -g 0 7 4 o 0 7 6 -g 0 7 8 4 0 9 0 -1 0 9 2 4 0 9 4 -6 0 9 6 4 0 9 8 -1 1 0 0 2 1 0 2 -g 1 0 4 1k 1 0 6 -34 1 0 8 3w 1 0 a -34 1 0 c 1k 1 0 e -g 1 0 g 2 1 2 0 -b 1 2 2 1w 1 2 4 -4w 1 2 6 6s 1 2 8 -5a 1 2 a 24 1 2 c -8 1 2 e -4 1 2 g 1 1 4 0 o 1 4 2 -32 1 4 4 5g 1 4 6 -4q 1 4 8 28 1 4 a -y 1 4 c k 1 4 e -6 1 6 0 -o 1 6 2 2e 1 6 4 -32 1 6 6 1o 1 6 8 -k 1 6 a e 1 6 c -6 1 8 0 b 1 8 2 -z 1 8 4 12 1 8 6 -e 1 8 8 -1 1 8 a 1 1 a 0 -2 1 a 2 6 1 a 4 -6 1 a 6 2 2 1 0 e 2 1 2 -2s 2 1 4 8g 2 1 6 -e4 2 1 8 dw 2 1 a -7w 2 1 c 28 2 1 e -4 2 1 g -2 2 3 0 -1c 2 3 2 6s 2 3 4 -d4 2 3 6 bg 2 3 8 -3k 2 3 a -k 2 3 c 8 2 3 e 4 2 5 0 1w 2 5 2 -7c 2 5 4 9w 2 5 6 -5s 2 5 8 30 2 5 a -2w 2 5 c 18 2 7 0 -1c 2 7 2 44 2 7 4 -3k 2 7 6 8 2 7 8 g 2 7 a 4 2 9 0 e 2 9 2 -18 2 9 4 18 2 9 6 -c 2 9 8 -2 3 0 0 -4 3 0 2 10 3 0 4 -3o 3 0 6 78 3 0 8 -8c 3 0 a 5o 3 0 c -24 3 0 e c 3 2 0 14 3 2 2 -7o 3 2 4 jc 3 2 6 -mc 3 2 8 ag 3 2 a 10 3 2 c -2g 3 2 e k 3 4 0 -2o 3 4 2 d4 3 4 4 -jc 3 4 6 8g 3 4 8 -g 3 4 a 3c 3 4 c -2g 3 6 0 2o 3 6 2 -ag 3 6 4 8w 3 6 6 g 3 6 8 w 3 6 a -2g 3 8 0 -14 3 8 2 4c 3 8 4 -30 3 8 6 -s 3 8 8 k 3 a 0 4 3 a 2 -g 3 a 4 c 4 1 0 -g 4 1 2 4w 4 1 4 -gg 4 1 6 pc 4 1 8 -j4 4 1 a 5s 4 1 c g 4 1 e -g 4 3 0 1s 4 3 2 -eo 4 3 4 q8 4 3 6 -80 4 3 8 -dc 4 3 a 8g 4 3 c -g 4 5 0 -2o 4 5 2 io 4 5 4 -hs 4 5 6 -1s 4 5 8 -4g 4 5 a 80 4 7 0 1s 4 7 2 -b4 4 7 4 28 4 7 6 7k 4 7 8 -g 4 9 0 -g 4 9 2 34 4 9 4 -1c 4 9 6 -g 5 0 2 -g 5 0 4 28 5 0 6 -4g 5 0 8 4g 5 0 a -28 5 0 c g 5 2 0 -g 5 2 2 a8 5 2 4 -q8 5 2 6 io 5 2 8 5s 5 2 a -b4 5 2 c 34 5 4 0 1c 5 4 2 -ls 5 4 4 jk 5 4 6 g0 5 4 8 -a8 5 4 a -4w 5 6 0 -1c 5 6 2 kg 5 6 4 w 5 6 6 -f4 5 6 8 -4w 5 8 0 g 5 8 2 -8w 5 8 4 -1s 5 8 6 34 5 a 2 g 6 1 2 -2o 6 1 4 9s 6 1 6 -cg 6 1 8 5c 6 1 a w 6 1 c -w 6 3 2 e8 6 3 4 -e8 6 3 6 -lc 6 3 8 sg 6 3 a -74 6 5 2 -n4 6 5 4 -3k 6 5 6 jk 6 5 8 74 6 7 2 e8 6 7 4 e8 6 7 6 -74 6 9 2 -2o 6 9 4 -w 7 2 2 -5c 7 2 4 ao 7 2 8 -ao 7 2 a 5c 7 4 2 e8 7 4 4 74 7 4 6 -sg 7 4 8 74 7 6 2 -e8 7 6 4 -lc 7 6 6 74 7 8 2 5c 7 8 4 5c 8 3 2 -3k 8 3 4 -3k 8 3 6 hs 8 3 8 -ao 8 5 2 74 8 5 4 e8 8 5 6 -74 8 7 2 -3k 8 7 4 -ao 9 4 4 -74 9 4 6 74 9 6 4 74"⟩
def p089 : Poly := polynomialFromCompact11 p089Payload

def p090Payload : CompactData.Payload := ⟨1013, "71 0 2 0 -1 0 2 2 8 0 2 4 -s 0 2 6 1k 0 2 8 -1y 0 2 a 1k 0 2 c -s 0 2 e 8 0 2 g -1 0 4 @2,4 2 -o 0 4 4 1o 0 4 6 -28 0 4 8 1o 0 4 a -o 0 4 c 4 0 6 0 -5 0 6 2 n 0 6 4 -15 0 6 6 z 0 6 8 -f 0 6 a 5 0 6 c -3 0 6 e 1 0 8 0 4 0 8 2 -g 0 8 4 o 0 8 6 -g 0 8 8 4 0 a 0 -1 0 a 2 4 0 a 4 -6 0 a 6 4 0 a 8 -1 1 1 0 2 1 1 2 -g 1 1 4 1k 1 1 6 -34 1 1 8 3w 1 1 a -34 1 1 c 1k 1 1 e -g 1 1 g 2 1 3 0 -b 1 3 2 1w 1 3 4 -4w 1 3 6 6s 1 3 8 -5a 1 3 a 24 1 3 c -8 1 3 e -4 1 3 g 1 1 5 0 o 1 5 2 -32 1 5 4 5g 1 5 6 -4q 1 5 8 28 1 5 a -y 1 5 c k 1 5 e -6 1 7 0 -o 1 7 2 2e 1 7 4 -32 1 7 6 1o 1 7 8 -k 1 7 a e 1 7 c -6 1 9 0 b 1 9 2 -z 1 9 4 12 1 9 6 -e 1 9 8 -1 1 9 a 1 1 b 0 -2 1 b 2 6 1 b 4 -6 1 b 6 2 2 2 0 e 2 2 2 -2s 2 2 4 8g 2 2 6 -e4 2 2 8 dw 2 2 a -7w 2 2 c 28 2 2 e -4 2 2 g -2 2 4 0 -1c 2 4 2 6s 2 4 4 -d4 2 4 6 bg 2 4 8 -3k 2 4 a -k 2 4 c 8 2 4 e 4 2 6 0 1w 2 6 2 -7c 2 6 4 9w 2 6 6 -5s 2 6 8 30 2 6 a -2w 2 6 c 18 2 8 0 -1c 2 8 2 44 2 8 4 -3k 2 8 6 8 2 8 8 g 2 8 a 4 2 a 0 e 2 a 2 -18 2 a 4 18 2 a 6 -c 2 a 8 -2 3 1 0 -4 3 1 2 10 3 1 4 -3o 3 1 6 78 3 1 8 -8c 3 1 a 5o 3 1 c -24 3 1 e c 3 3 0 14 3 3 2 -7o 3 3 4 jc 3 3 6 -mc 3 3 8 ag 3 3 a 10 3 3 c -2g 3 3 e k 3 5 0 -2o 3 5 2 d4 3 5 4 -jc 3 5 6 8g 3 5 8 -g 3 5 a 3c 3 5 c -2g 3 7 0 2o 3 7 2 -ag 3 7 4 8w 3 7 6 g 3 7 8 w 3 7 a -2g 3 9 0 -14 3 9 2 4c 3 9 4 -30 3 9 6 -s 3 9 8 k 3 b 0 4 3 b 2 -g 3 b 4 c 4 2 0 -g 4 2 2 4w 4 2 4 -gg 4 2 6 pc 4 2 8 -j4 4 2 a 5s 4 2 c g 4 2 e -g 4 4 0 1s 4 4 2 -eo 4 4 4 q8 4 4 6 -80 4 4 8 -dc 4 4 a 8g 4 4 c -g 4 6 0 -2o 4 6 2 io 4 6 4 -hs 4 6 6 -1s 4 6 8 -4g 4 6 a 80 4 8 0 1s 4 8 2 -b4 4 8 4 28 4 8 6 7k 4 8 8 -g 4 a 0 -g 4 a 2 34 4 a 4 -1c 4 a 6 -g 5 1 2 -g 5 1 4 28 5 1 6 -4g 5 1 8 4g 5 1 a -28 5 1 c g 5 3 0 -g 5 3 2 a8 5 3 4 -q8 5 3 6 io 5 3 8 5s 5 3 a -b4 5 3 c 34 5 5 0 1c 5 5 2 -ls 5 5 4 jk 5 5 6 g0 5 5 8 -a8 5 5 a -4w 5 7 0 -1c 5 7 2 kg 5 7 4 w 5 7 6 -f4 5 7 8 -4w 5 9 0 g 5 9 2 -8w 5 9 4 -1s 5 9 6 34 5 b 2 g 6 2 2 -2o 6 2 4 9s 6 2 6 -cg 6 2 8 5c 6 2 a w 6 2 c -w 6 4 2 e8 6 4 4 -e8 6 4 6 -lc 6 4 8 sg 6 4 a -74 6 6 2 -n4 6 6 4 -3k 6 6 6 jk 6 6 8 74 6 8 2 e8 6 8 4 e8 6 8 6 -74 6 a 2 -2o 6 a 4 -w 7 3 2 -5c 7 3 4 ao 7 3 8 -ao 7 3 a 5c 7 5 2 e8 7 5 4 74 7 5 6 -sg 7 5 8 74 7 7 2 -e8 7 7 4 -lc 7 7 6 74 7 9 2 5c 7 9 4 5c 8 4 2 -3k 8 4 4 -3k 8 4 6 hs 8 4 8 -ao 8 6 2 74 8 6 4 e8 8 6 6 -74 8 8 2 -3k 8 8 4 -ao 9 5 4 -74 9 5 6 74 9 7 4 74"⟩
def p090 : Poly := polynomialFromCompact11 p090Payload

def p091Payload : CompactData.Payload := ⟨577, "40 0 3 0 -1 0 3 2 7 0 3 4 -l 0 3 6 z 0 3 8 -z 0 3 a l 0 3 c -7 0 3 e 1 0 5 0 1 0 5 2 -6 0 5 4 f 0 5 6 -k 0 5 8 f 0 5 a -6 0 5 c 1 0 7 0 -1 0 7 2 5 0 7 4 -a 0 7 6 a 0 7 8 -5 0 7 a 1 1 2 0 -2 1 2 2 a 1 2 4 -i 1 2 6 a 1 2 8 a 1 2 a -i 1 2 c a 1 2 e -2 1 4 0 2 1 4 4 -u 1 4 6 28 1 4 8 -2i 1 4 a 1c 1 4 c -a 1 6 0 -2 1 6 2 -2 1 6 4 s 1 6 6 -1g 1 6 8 12 1 6 a -a 1 8 0 2 1 8 2 -4 1 8 6 4 1 8 8 -2 2 1 0 4 2 1 2 -o 2 1 4 1o 2 1 6 -28 2 1 8 1o 2 1 a -o 2 1 c 4 2 3 0 -c 2 3 2 1c 2 3 4 -18 2 3 6 -1s 2 3 8 4c 2 3 a -34 2 3 c s 2 5 0 k 2 5 2 -1o 2 5 4 8 2 5 6 3s 2 5 8 -4c 2 5 a 1g 2 7 0 -c 2 7 2 o 2 7 4 g 2 7 6 -1k 2 7 8 s 2 9 0 4 2 9 2 -8 2 9 4 4 3 2 0 g 3 2 2 -2o 3 2 4 5s 3 2 6 -5c 3 2 8 1c 3 2 a w 3 2 c -g 3 4 0 -w 3 4 2 40 3 4 4 -2o 3 4 6 -74 3 4 8 ao 3 4 a -40 3 6 0 w 3 6 2 -34 3 6 4 -g 3 6 6 6o 3 6 8 -40 3 8 0 -g 3 8 2 1c 3 8 4 -g 3 8 6 -g 4 1 2 g 4 1 4 -1s 4 1 6 2o 4 1 8 -1s 4 1 a g 4 3 0 g 4 3 2 -4w 4 3 4 80 4 3 6 w 4 3 8 -8g 4 3 a 40 4 5 0 -w 4 5 2 74 4 5 4 -w 4 5 6 -g0 4 5 8 ao 4 7 0 g 4 7 2 -40 4 7 4 -g 4 7 6 40 4 9 2 g 5 2 2 2o 5 2 4 -74 5 2 6 5c 5 2 a -w 5 4 2 -80 5 4 4 2o 5 4 6 io 5 4 8 -dc 5 6 2 80 5 6 4 5c 5 6 6 -dc 5 8 2 -2o 5 8 4 -w 6 3 2 5c 6 3 4 -5c 6 3 6 -5c 6 3 8 5c 6 5 2 -8w 6 5 4 -ao 6 5 6 jk 6 7 2 5c 6 7 4 5c 7 4 2 3k 7 4 4 74 7 4 6 -ao 7 6 2 -3k 7 6 4 -ao 8 5 4 74"⟩
def p091 : Poly := polynomialFromCompact11 p091Payload

theorem traceBlock000_decoded :
    (#[p000Payload,p001Payload,p002Payload,p003Payload,p004Payload,p005Payload,p006Payload,p007Payload,p008Payload,p009Payload,p010Payload,p011Payload,p012Payload,p013Payload,p014Payload,p015Payload,p016Payload,p017Payload,p018Payload,p019Payload,p020Payload,p021Payload,p022Payload,p023Payload,p024Payload,p025Payload,p026Payload,p027Payload,p028Payload,p029Payload,p030Payload,p031Payload,p032Payload,p033Payload,p034Payload,p035Payload,p036Payload,p037Payload,p038Payload,p039Payload,p040Payload,p041Payload,p042Payload,p043Payload,p044Payload,p045Payload,p046Payload,p047Payload,p048Payload,p049Payload,p050Payload,p051Payload,p052Payload,p053Payload,p054Payload,p055Payload,p056Payload,p057Payload,p058Payload,p059Payload,p060Payload,p061Payload,p062Payload,p063Payload,p064Payload,p065Payload,p066Payload,p067Payload,p068Payload,p069Payload,p070Payload,p071Payload,p072Payload,p073Payload,p074Payload,p075Payload,p076Payload,p077Payload,p078Payload,p079Payload,p080Payload,p081Payload,p082Payload,p083Payload,p084Payload,p085Payload,p086Payload,p087Payload,p088Payload,p089Payload,p090Payload,p091Payload]).all
      (fun p => (CompactData.parse p (CompactData.readList readTerm)).isSome) = true := by
  native_decide

end DiskCovering.N11.RootQuadraticTrace11
