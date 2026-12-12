module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Catalog
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block000
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block001
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block002
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block003
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block004
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block005
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block006
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block007
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block008
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block009
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block010
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block011
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block012
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block013
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block014
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block015
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block016
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block017
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block018
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block019

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect
open DiskCovering.Geometry.Basic (length)

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := Data.check

/-- Supply the checked blocks in the original row order. Each member can
be the `checkedRows` from a packed block, or a checked plain list. A block
that references checked source certificates can prove the source part from
those theorems, evaluate the new finite conditions once for the block, and
combine the two proofs into `rows.all accept = true`. -/
def blocks : List {rows : List Row // rows.all accept = true} := [
    Block000.checkedRows,
    Block001.checkedRows,
    Block002.checkedRows,
    Block003.checkedRows,
    Block004.checkedRows,
    Block005.checkedRows,
    Block006.checkedRows,
    Block007.checkedRows,
    Block008.checkedRows,
    Block009.checkedRows,
    Block010.checkedRows,
    Block011.checkedRows,
    Block012.checkedRows,
    Block013.checkedRows,
    Block014.checkedRows,
    Block015.checkedRows,
    Block016.checkedRows,
    Block017.checkedRows,
    Block018.checkedRows,
    Block019.checkedRows
  ]

/-- Use the original list for consumers that locate rows by membership or key. -/
private def checkedRows := DiskCovering.Exact.Certificate.IndexedBlocks.flattenCheckedLists accept blocks

@[no_expose] def actual : List Row := checkedRows.val

/-- The original list and its proof are also the whole-list `actual_check`
export for an existing consumer that already uses that name. -/
theorem all_checked : actual.all accept = true := checkedRows.property

theorem checked_of_mem (row : Row) (member : row ∈ actual) :
    accept row = true := List.all_eq_true.mp all_checked row member

/-- Use the same ordered blocks when consumers take an original row index. -/
def checkedTable : DiskCovering.Exact.Certificate.IndexedBlocks.Checked (fun row => accept row = true) :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists accept blocks

/-- Use the individual block lengths to recover a fixed source row count. -/
theorem checkedTable_size :
    checkedTable.val.size = (blocks.map (List.length ∘ Subtype.val)).sum :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size accept blocks

/-- Relate the indexed table size directly to `actual.length` without unfolding rows. -/
theorem checkedTable_size_actual : checkedTable.val.size = actual.length :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size_eq accept blocks checkedTable rfl actual rfl

theorem actual_check (i : Fin checkedTable.val.size) :
    accept (checkedTable.val.get i) = true := checkedTable.property i

theorem row_binding (i : Fin checkedTable.val.size) :
    actual[i.val]? = some (checkedTable.val.get i) := by
  have hrows : actual = (blocks.map Subtype.val).flatten := rfl
  rw [hrows, ← List.map_id (blocks.map Subtype.val).flatten]
  exact DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map accept blocks id i

def choices (i : Fin 674) : List Ticket :=
  if i.val<377 then
    if i.val<211 then
      if i.val<109 then
        if i.val<61 then
          if i.val<38 then
            if i.val<25 then
              if i.val<19 then
                if i.val<17 then
                  if i.val<16 then
                    if i.val=7 then Block000.word007 else []
                  else if i.val=16 then Block000.word016
                  else
                    []
                else if i.val=17 then Block000.word017
                else
                  if i.val=18 then Block000.word018 else []
              else if i.val=19 then Block000.word019
              else
                if i.val<22 then
                  if i.val=21 then Block000.word021 else []
                else if i.val=22 then Block000.word022
                else
                  if i.val=24 then Block000.word024 else []
            else if i.val=25 then Block000.word025
            else
              if i.val<30 then
                if i.val<27 then
                  if i.val=26 then Block000.word026 else []
                else if i.val=27 then Block000.word027
                else
                  if i.val=29 then Block000.word029 else []
              else if i.val=30 then Block000.word030
              else
                if i.val<32 then
                  if i.val=31 then Block000.word031 else []
                else if i.val=32 then Block000.word032
                else
                  if i.val=37 then Block000.word037 else []
          else if i.val=38 then Block000.word038
          else
            if i.val<49 then
              if i.val<43 then
                if i.val<41 then
                  if i.val<40 then
                    if i.val=39 then Block000.word039 else []
                  else if i.val=40 then Block000.word040
                  else
                    []
                else if i.val=41 then Block000.word041
                else
                  if i.val=42 then Block000.word042 else []
              else if i.val=43 then Block000.word043
              else
                if i.val<47 then
                  if i.val=46 then Block000.word046 else []
                else if i.val=47 then Block000.word047
                else
                  if i.val=48 then Block000.word048 else []
            else if i.val=49 then Block000.word049
            else
              if i.val<55 then
                if i.val<52 then
                  if i.val=50 then Block000.word050 else []
                else if i.val=52 then Block000.word052
                else
                  if i.val=54 then Block001.word054 else []
              else if i.val=55 then Block001.word055
              else
                if i.val<57 then
                  if i.val=56 then Block001.word056 else []
                else if i.val=57 then Block001.word057
                else
                  if i.val=60 then Block001.word060 else []
        else if i.val=61 then Block001.word061
        else
          if i.val<87 then
            if i.val<77 then
              if i.val<70 then
                if i.val<68 then
                  if i.val<67 then
                    if i.val=62 then Block001.word062 else []
                  else if i.val=67 then Block001.word067
                  else
                    []
                else if i.val=68 then Block001.word068
                else
                  if i.val=69 then Block001.word069 else []
              else if i.val=70 then Block001.word070
              else
                if i.val<72 then
                  if i.val=71 then Block001.word071 else []
                else if i.val=72 then Block001.word072
                else
                  if i.val=73 then Block001.word073 else []
            else if i.val=77 then Block001.word077
            else
              if i.val<81 then
                if i.val<79 then
                  if i.val=78 then Block001.word078 else []
                else if i.val=79 then Block001.word079
                else
                  if i.val=80 then Block001.word080 else []
              else if i.val=81 then Block001.word081
              else
                if i.val<84 then
                  if i.val=82 then Block001.word082 else []
                else if i.val=84 then Block001.word084
                else
                  if i.val=85 then Block001.word085 else []
          else if i.val=87 then Block001.word087
          else
            if i.val<98 then
              if i.val<93 then
                if i.val<90 then
                  if i.val<89 then
                    if i.val=88 then Block001.word088 else []
                  else if i.val=89 then Block001.word089
                  else
                    []
                else if i.val=90 then Block001.word090
                else
                  if i.val=91 then Block001.word091 else []
              else if i.val=93 then Block001.word093
              else
                if i.val<96 then
                  if i.val=94 then Block002.word094 else []
                else if i.val=96 then Block002.word096
                else
                  if i.val=97 then Block002.word097 else []
            else if i.val=98 then Block002.word098
            else
              if i.val<104 then
                if i.val<100 then
                  if i.val=99 then Block002.word099 else []
                else if i.val=100 then Block002.word100
                else
                  if i.val=102 then Block002.word102 else []
              else if i.val=104 then Block002.word104
              else
                if i.val<106 then
                  if i.val=105 then Block002.word105 else []
                else if i.val=106 then Block002.word106
                else
                  if i.val=108 then Block002.word108 else []
      else if i.val=109 then Block002.word109
      else
        if i.val<166 then
          if i.val<135 then
            if i.val<120 then
              if i.val<114 then
                if i.val<112 then
                  if i.val<111 then
                    if i.val=110 then Block002.word110 else []
                  else if i.val=111 then Block002.word111
                  else
                    []
                else if i.val=112 then Block002.word112
                else
                  if i.val=113 then Block002.word113 else []
              else if i.val=114 then Block002.word114
              else
                if i.val<117 then
                  if i.val=116 then Block002.word116 else []
                else if i.val=117 then Block002.word117
                else
                  if i.val=118 then Block002.word118 else []
            else if i.val=120 then Block002.word120
            else
              if i.val<128 then
                if i.val<125 then
                  if i.val=122 then Block002.word122 else []
                else if i.val=125 then Block002.word125
                else
                  if i.val=127 then Block002.word127 else []
              else if i.val=128 then Block002.word128
              else
                if i.val<133 then
                  if i.val=129 then Block002.word129 else []
                else if i.val=133 then Block002.word133
                else
                  if i.val=134 then Block002.word134 else []
          else if i.val=135 then Block003.word135
          else
            if i.val<148 then
              if i.val<143 then
                if i.val<140 then
                  if i.val<138 then
                    if i.val=137 then Block003.word137 else []
                  else if i.val=138 then Block003.word138
                  else
                    []
                else if i.val=140 then Block003.word140
                else
                  if i.val=142 then Block003.word142 else []
              else if i.val=143 then Block003.word143
              else
                if i.val<146 then
                  if i.val=144 then Block003.word144 else []
                else if i.val=146 then Block003.word146
                else
                  if i.val=147 then Block003.word147 else []
            else if i.val=148 then Block003.word148
            else
              if i.val<162 then
                if i.val<157 then
                  if i.val=156 then Block003.word156 else []
                else if i.val=157 then Block003.word157
                else
                  if i.val=161 then Block003.word161 else []
              else if i.val=162 then Block003.word162
              else
                if i.val<164 then
                  if i.val=163 then Block003.word163 else []
                else if i.val=164 then Block003.word164
                else
                  if i.val=165 then Block003.word165 else []
        else if i.val=166 then Block003.word166
        else
          if i.val<186 then
            if i.val<176 then
              if i.val<172 then
                if i.val<169 then
                  if i.val<168 then
                    if i.val=167 then Block003.word167 else []
                  else if i.val=168 then Block003.word168
                  else
                    []
                else if i.val=169 then Block003.word169
                else
                  if i.val=171 then Block003.word171 else []
              else if i.val=172 then Block003.word172
              else
                if i.val<174 then
                  if i.val=173 then Block003.word173 else []
                else if i.val=174 then Block003.word174
                else
                  if i.val=175 then Block003.word175 else []
            else if i.val=176 then Block003.word176
            else
              if i.val<181 then
                if i.val<178 then
                  if i.val=177 then Block003.word177 else []
                else if i.val=178 then Block004.word178
                else
                  if i.val=180 then Block004.word180 else []
              else if i.val=181 then Block004.word181
              else
                if i.val<183 then
                  if i.val=182 then Block004.word182 else []
                else if i.val=183 then Block004.word183
                else
                  if i.val=184 then Block004.word184 else []
          else if i.val=186 then Block004.word186
          else
            if i.val<200 then
              if i.val<194 then
                if i.val<192 then
                  if i.val<191 then
                    if i.val=190 then Block004.word190 else []
                  else if i.val=191 then Block004.word191
                  else
                    []
                else if i.val=192 then Block004.word192
                else
                  if i.val=193 then Block004.word193 else []
              else if i.val=194 then Block004.word194
              else
                if i.val<198 then
                  if i.val=195 then Block004.word195 else []
                else if i.val=198 then Block004.word198
                else
                  if i.val=199 then Block004.word199 else []
            else if i.val=200 then Block004.word200
            else
              if i.val<207 then
                if i.val<205 then
                  if i.val=201 then Block004.word201 else []
                else if i.val=205 then Block004.word205
                else
                  if i.val=206 then Block004.word206 else []
              else if i.val=207 then Block004.word207
              else
                if i.val<209 then
                  if i.val=208 then Block004.word208 else []
                else if i.val=209 then Block004.word209
                else
                  if i.val=210 then Block004.word210 else []
    else if i.val=211 then Block004.word211
    else
      if i.val<301 then
        if i.val<260 then
          if i.val<235 then
            if i.val<222 then
              if i.val<217 then
                if i.val<215 then
                  if i.val<213 then
                    if i.val=212 then Block004.word212 else []
                  else if i.val=213 then Block004.word213
                  else
                    []
                else if i.val=215 then Block004.word215
                else
                  if i.val=216 then Block004.word216 else []
              else if i.val=217 then Block005.word217
              else
                if i.val<219 then
                  if i.val=218 then Block005.word218 else []
                else if i.val=219 then Block005.word219
                else
                  if i.val=221 then Block005.word221 else []
            else if i.val=222 then Block005.word222
            else
              if i.val<228 then
                if i.val<224 then
                  if i.val=223 then Block005.word223 else []
                else if i.val=224 then Block005.word224
                else
                  if i.val=225 then Block005.word225 else []
              else if i.val=228 then Block005.word228
              else
                if i.val<233 then
                  if i.val=232 then Block005.word232 else []
                else if i.val=233 then Block005.word233
                else
                  if i.val=234 then Block005.word234 else []
          else if i.val=235 then Block005.word235
          else
            if i.val<251 then
              if i.val<244 then
                if i.val<239 then
                  if i.val<237 then
                    if i.val=236 then Block005.word236 else []
                  else if i.val=237 then Block005.word237
                  else
                    []
                else if i.val=239 then Block005.word239
                else
                  if i.val=243 then Block005.word243 else []
              else if i.val=244 then Block005.word244
              else
                if i.val<249 then
                  if i.val=246 then Block005.word246 else []
                else if i.val=249 then Block005.word249
                else
                  if i.val=250 then Block005.word250 else []
            else if i.val=251 then Block005.word251
            else
              if i.val<255 then
                if i.val<253 then
                  if i.val=252 then Block005.word252 else []
                else if i.val=253 then Block005.word253
                else
                  if i.val=254 then Block005.word254 else []
              else if i.val=255 then Block005.word255
              else
                if i.val<258 then
                  if i.val=257 then Block005.word257 else []
                else if i.val=258 then Block005.word258
                else
                  if i.val=259 then Block006.word259 else []
        else if i.val=260 then Block006.word260
        else
          if i.val<280 then
            if i.val<272 then
              if i.val<268 then
                if i.val<264 then
                  if i.val<263 then
                    if i.val=262 then Block006.word262 else []
                  else if i.val=263 then Block006.word263
                  else
                    []
                else if i.val=264 then Block006.word264
                else
                  if i.val=265 then Block006.word265 else []
              else if i.val=268 then Block006.word268
              else
                if i.val<270 then
                  if i.val=269 then Block006.word269 else []
                else if i.val=270 then Block006.word270
                else
                  if i.val=271 then Block006.word271 else []
            else if i.val=272 then Block006.word272
            else
              if i.val<276 then
                if i.val<274 then
                  if i.val=273 then Block006.word273 else []
                else if i.val=274 then Block006.word274
                else
                  if i.val=275 then Block006.word275 else []
              else if i.val=276 then Block006.word276
              else
                if i.val<278 then
                  if i.val=277 then Block006.word277 else []
                else if i.val=278 then Block006.word278
                else
                  if i.val=279 then Block006.word279 else []
          else if i.val=280 then Block006.word280
          else
            if i.val<290 then
              if i.val<286 then
                if i.val<283 then
                  if i.val<282 then
                    if i.val=281 then Block006.word281 else []
                  else if i.val=282 then Block006.word282
                  else
                    []
                else if i.val=283 then Block006.word283
                else
                  if i.val=284 then Block006.word284 else []
              else if i.val=286 then Block006.word286
              else
                if i.val<288 then
                  if i.val=287 then Block006.word287 else []
                else if i.val=288 then Block006.word288
                else
                  if i.val=289 then Block006.word289 else []
            else if i.val=290 then Block006.word290
            else
              if i.val<294 then
                if i.val<292 then
                  if i.val=291 then Block007.word291 else []
                else if i.val=292 then Block007.word292
                else
                  if i.val=293 then Block007.word293 else []
              else if i.val=294 then Block007.word294
              else
                if i.val<299 then
                  if i.val=297 then Block007.word297 else []
                else if i.val=299 then Block007.word299
                else
                  if i.val=300 then Block007.word300 else []
      else if i.val=301 then Block007.word301
      else
        if i.val<342 then
          if i.val<321 then
            if i.val<313 then
              if i.val<309 then
                if i.val<304 then
                  if i.val<303 then
                    if i.val=302 then Block007.word302 else []
                  else if i.val=303 then Block007.word303
                  else
                    []
                else if i.val=304 then Block007.word304
                else
                  if i.val=305 then Block007.word305 else []
              else if i.val=309 then Block007.word309
              else
                if i.val<311 then
                  if i.val=310 then Block007.word310 else []
                else if i.val=311 then Block007.word311
                else
                  if i.val=312 then Block007.word312 else []
            else if i.val=313 then Block007.word313
            else
              if i.val<317 then
                if i.val<315 then
                  if i.val=314 then Block007.word314 else []
                else if i.val=315 then Block007.word315
                else
                  if i.val=316 then Block007.word316 else []
              else if i.val=317 then Block007.word317
              else
                if i.val<319 then
                  if i.val=318 then Block007.word318 else []
                else if i.val=319 then Block007.word319
                else
                  if i.val=320 then Block007.word320 else []
          else if i.val=321 then Block007.word321
          else
            if i.val<332 then
              if i.val<327 then
                if i.val<324 then
                  if i.val<323 then
                    if i.val=322 then Block007.word322 else []
                  else if i.val=323 then Block007.word323
                  else
                    []
                else if i.val=324 then Block007.word324
                else
                  if i.val=326 then Block008.word326 else []
              else if i.val=327 then Block008.word327
              else
                if i.val<329 then
                  if i.val=328 then Block008.word328 else []
                else if i.val=329 then Block008.word329
                else
                  if i.val=330 then Block008.word330 else []
            else if i.val=332 then Block008.word332
            else
              if i.val<337 then
                if i.val<335 then
                  if i.val=334 then Block008.word334 else []
                else if i.val=335 then Block008.word335
                else
                  if i.val=336 then Block008.word336 else []
              else if i.val=337 then Block008.word337
              else
                if i.val<339 then
                  if i.val=338 then Block008.word338 else []
                else if i.val=339 then Block008.word339
                else
                  if i.val=341 then Block008.word341 else []
        else if i.val=342 then Block008.word342
        else
          if i.val<359 then
            if i.val<351 then
              if i.val<347 then
                if i.val<345 then
                  if i.val<344 then
                    if i.val=343 then Block008.word343 else []
                  else if i.val=344 then Block008.word344
                  else
                    []
                else if i.val=345 then Block008.word345
                else
                  if i.val=346 then Block008.word346 else []
              else if i.val=347 then Block008.word347
              else
                if i.val<349 then
                  if i.val=348 then Block008.word348 else []
                else if i.val=349 then Block008.word349
                else
                  if i.val=350 then Block008.word350 else []
            else if i.val=351 then Block008.word351
            else
              if i.val<355 then
                if i.val<353 then
                  if i.val=352 then Block008.word352 else []
                else if i.val=353 then Block008.word353
                else
                  if i.val=354 then Block008.word354 else []
              else if i.val=355 then Block008.word355
              else
                if i.val<357 then
                  if i.val=356 then Block008.word356 else []
                else if i.val=357 then Block009.word357
                else
                  if i.val=358 then Block009.word358 else []
          else if i.val=359 then Block009.word359
          else
            if i.val<368 then
              if i.val<363 then
                if i.val<361 then
                  if i.val=360 then Block009.word360 else []
                else if i.val=361 then Block009.word361
                else
                  if i.val=362 then Block009.word362 else []
              else if i.val=363 then Block009.word363
              else
                if i.val<366 then
                  if i.val=365 then Block009.word365 else []
                else if i.val=366 then Block009.word366
                else
                  if i.val=367 then Block009.word367 else []
            else if i.val=368 then Block009.word368
            else
              if i.val<372 then
                if i.val<370 then
                  if i.val=369 then Block009.word369 else []
                else if i.val=370 then Block009.word370
                else
                  if i.val=371 then Block009.word371 else []
              else if i.val=372 then Block009.word372
              else
                if i.val<374 then
                  if i.val=373 then Block009.word373 else []
                else if i.val=374 then Block009.word374
                else
                  if i.val=375 then Block009.word375 else []
  else if i.val=377 then Block009.word377
  else
    if i.val<522 then
      if i.val<449 then
        if i.val<414 then
          if i.val<395 then
            if i.val<386 then
              if i.val<382 then
                if i.val<380 then
                  if i.val<379 then
                    if i.val=378 then Block009.word378 else []
                  else if i.val=379 then Block009.word379
                  else
                    []
                else if i.val=380 then Block009.word380
                else
                  if i.val=381 then Block009.word381 else []
              else if i.val=382 then Block009.word382
              else
                if i.val<384 then
                  if i.val=383 then Block009.word383 else []
                else if i.val=384 then Block009.word384
                else
                  if i.val=385 then Block009.word385 else []
            else if i.val=386 then Block009.word386
            else
              if i.val<390 then
                if i.val<388 then
                  if i.val=387 then Block010.word387 else []
                else if i.val=388 then Block010.word388
                else
                  if i.val=389 then Block010.word389 else []
              else if i.val=390 then Block010.word390
              else
                if i.val<393 then
                  if i.val=392 then Block010.word392 else []
                else if i.val=393 then Block010.word393
                else
                  if i.val=394 then Block010.word394 else []
          else if i.val=395 then Block010.word395
          else
            if i.val<404 then
              if i.val<400 then
                if i.val<398 then
                  if i.val<397 then
                    if i.val=396 then Block010.word396 else []
                  else if i.val=397 then Block010.word397
                  else
                    []
                else if i.val=398 then Block010.word398
                else
                  if i.val=399 then Block010.word399 else []
              else if i.val=400 then Block010.word400
              else
                if i.val<402 then
                  if i.val=401 then Block010.word401 else []
                else if i.val=402 then Block010.word402
                else
                  if i.val=403 then Block010.word403 else []
            else if i.val=404 then Block010.word404
            else
              if i.val<410 then
                if i.val<407 then
                  if i.val=405 then Block010.word405 else []
                else if i.val=407 then Block010.word407
                else
                  if i.val=409 then Block010.word409 else []
              else if i.val=410 then Block010.word410
              else
                if i.val<412 then
                  if i.val=411 then Block010.word411 else []
                else if i.val=412 then Block010.word412
                else
                  if i.val=413 then Block010.word413 else []
        else if i.val=414 then Block010.word414
        else
          if i.val<432 then
            if i.val<423 then
              if i.val<419 then
                if i.val<417 then
                  if i.val<416 then
                    if i.val=415 then Block010.word415 else []
                  else if i.val=416 then Block010.word416
                  else
                    []
                else if i.val=417 then Block010.word417
                else
                  if i.val=418 then Block011.word418 else []
              else if i.val=419 then Block011.word419
              else
                if i.val<421 then
                  if i.val=420 then Block011.word420 else []
                else if i.val=421 then Block011.word421
                else
                  if i.val=422 then Block011.word422 else []
            else if i.val=423 then Block011.word423
            else
              if i.val<428 then
                if i.val<426 then
                  if i.val=424 then Block011.word424 else []
                else if i.val=426 then Block011.word426
                else
                  if i.val=427 then Block011.word427 else []
              else if i.val=428 then Block011.word428
              else
                if i.val<430 then
                  if i.val=429 then Block011.word429 else []
                else if i.val=430 then Block011.word430
                else
                  if i.val=431 then Block011.word431 else []
          else if i.val=432 then Block011.word432
          else
            if i.val<441 then
              if i.val<437 then
                if i.val<435 then
                  if i.val<434 then
                    if i.val=433 then Block011.word433 else []
                  else if i.val=434 then Block011.word434
                  else
                    []
                else if i.val=435 then Block011.word435
                else
                  if i.val=436 then Block011.word436 else []
              else if i.val=437 then Block011.word437
              else
                if i.val<439 then
                  if i.val=438 then Block011.word438 else []
                else if i.val=439 then Block011.word439
                else
                  if i.val=440 then Block011.word440 else []
            else if i.val=441 then Block011.word441
            else
              if i.val<445 then
                if i.val<443 then
                  if i.val=442 then Block011.word442 else []
                else if i.val=443 then Block011.word443
                else
                  if i.val=444 then Block011.word444 else []
              else if i.val=445 then Block011.word445
              else
                if i.val<447 then
                  if i.val=446 then Block011.word446 else []
                else if i.val=447 then Block012.word447
                else
                  if i.val=448 then Block012.word448 else []
      else if i.val=449 then Block012.word449
      else
        if i.val<486 then
          if i.val<469 then
            if i.val<459 then
              if i.val<454 then
                if i.val<452 then
                  if i.val<451 then
                    if i.val=450 then Block012.word450 else []
                  else if i.val=451 then Block012.word451
                  else
                    []
                else if i.val=452 then Block012.word452
                else
                  if i.val=453 then Block012.word453 else []
              else if i.val=454 then Block012.word454
              else
                if i.val<456 then
                  if i.val=455 then Block012.word455 else []
                else if i.val=456 then Block012.word456
                else
                  if i.val=457 then Block012.word457 else []
            else if i.val=459 then Block012.word459
            else
              if i.val<465 then
                if i.val<461 then
                  if i.val=460 then Block012.word460 else []
                else if i.val=461 then Block012.word461
                else
                  if i.val=464 then Block012.word464 else []
              else if i.val=465 then Block012.word465
              else
                if i.val<467 then
                  if i.val=466 then Block012.word466 else []
                else if i.val=467 then Block012.word467
                else
                  if i.val=468 then Block012.word468 else []
          else if i.val=469 then Block012.word469
          else
            if i.val<478 then
              if i.val<474 then
                if i.val<472 then
                  if i.val<471 then
                    if i.val=470 then Block012.word470 else []
                  else if i.val=471 then Block012.word471
                  else
                    []
                else if i.val=472 then Block012.word472
                else
                  if i.val=473 then Block012.word473 else []
              else if i.val=474 then Block012.word474
              else
                if i.val<476 then
                  if i.val=475 then Block012.word475 else []
                else if i.val=476 then Block012.word476
                else
                  if i.val=477 then Block012.word477 else []
            else if i.val=478 then Block013.word478
            else
              if i.val<482 then
                if i.val<480 then
                  if i.val=479 then Block013.word479 else []
                else if i.val=480 then Block013.word480
                else
                  if i.val=481 then Block013.word481 else []
              else if i.val=482 then Block013.word482
              else
                if i.val<484 then
                  if i.val=483 then Block013.word483 else []
                else if i.val=484 then Block013.word484
                else
                  if i.val=485 then Block013.word485 else []
        else if i.val=486 then Block013.word486
        else
          if i.val<503 then
            if i.val<495 then
              if i.val<491 then
                if i.val<489 then
                  if i.val<488 then
                    if i.val=487 then Block013.word487 else []
                  else if i.val=488 then Block013.word488
                  else
                    []
                else if i.val=489 then Block013.word489
                else
                  if i.val=490 then Block013.word490 else []
              else if i.val=491 then Block013.word491
              else
                if i.val<493 then
                  if i.val=492 then Block013.word492 else []
                else if i.val=493 then Block013.word493
                else
                  if i.val=494 then Block013.word494 else []
            else if i.val=495 then Block013.word495
            else
              if i.val<499 then
                if i.val<497 then
                  if i.val=496 then Block013.word496 else []
                else if i.val=497 then Block013.word497
                else
                  if i.val=498 then Block013.word498 else []
              else if i.val=499 then Block013.word499
              else
                if i.val<501 then
                  if i.val=500 then Block013.word500 else []
                else if i.val=501 then Block013.word501
                else
                  if i.val=502 then Block013.word502 else []
          else if i.val=503 then Block013.word503
          else
            if i.val<513 then
              if i.val<508 then
                if i.val<506 then
                  if i.val<505 then
                    if i.val=504 then Block013.word504 else []
                  else if i.val=505 then Block013.word505
                  else
                    []
                else if i.val=506 then Block014.word506
                else
                  if i.val=507 then Block014.word507 else []
              else if i.val=508 then Block014.word508
              else
                if i.val<510 then
                  if i.val=509 then Block014.word509 else []
                else if i.val=510 then Block014.word510
                else
                  if i.val=511 then Block014.word511 else []
            else if i.val=513 then Block014.word513
            else
              if i.val<518 then
                if i.val<515 then
                  if i.val=514 then Block014.word514 else []
                else if i.val=515 then Block014.word515
                else
                  if i.val=516 then Block014.word516 else []
              else if i.val=518 then Block014.word518
              else
                if i.val<520 then
                  if i.val=519 then Block014.word519 else []
                else if i.val=520 then Block014.word520
                else
                  if i.val=521 then Block014.word521 else []
    else if i.val=522 then Block014.word522
    else
      if i.val<600 then
        if i.val<560 then
          if i.val<541 then
            if i.val<531 then
              if i.val<527 then
                if i.val<525 then
                  if i.val<524 then
                    if i.val=523 then Block014.word523 else []
                  else if i.val=524 then Block014.word524
                  else
                    []
                else if i.val=525 then Block014.word525
                else
                  if i.val=526 then Block014.word526 else []
              else if i.val=527 then Block014.word527
              else
                if i.val<529 then
                  if i.val=528 then Block014.word528 else []
                else if i.val=529 then Block014.word529
                else
                  if i.val=530 then Block014.word530 else []
            else if i.val=531 then Block014.word531
            else
              if i.val<536 then
                if i.val<533 then
                  if i.val=532 then Block014.word532 else []
                else if i.val=533 then Block014.word533
                else
                  if i.val=534 then Block014.word534 else []
              else if i.val=536 then Block014.word536
              else
                if i.val<538 then
                  if i.val=537 then Block015.word537 else []
                else if i.val=538 then Block015.word538
                else
                  if i.val=539 then Block015.word539 else []
          else if i.val=541 then Block015.word541
          else
            if i.val<551 then
              if i.val<547 then
                if i.val<545 then
                  if i.val<543 then
                    if i.val=542 then Block015.word542 else []
                  else if i.val=543 then Block015.word543
                  else
                    []
                else if i.val=545 then Block015.word545
                else
                  if i.val=546 then Block015.word546 else []
              else if i.val=547 then Block015.word547
              else
                if i.val<549 then
                  if i.val=548 then Block015.word548 else []
                else if i.val=549 then Block015.word549
                else
                  if i.val=550 then Block015.word550 else []
            else if i.val=551 then Block015.word551
            else
              if i.val<556 then
                if i.val<553 then
                  if i.val=552 then Block015.word552 else []
                else if i.val=553 then Block015.word553
                else
                  if i.val=555 then Block015.word555 else []
              else if i.val=556 then Block015.word556
              else
                if i.val<558 then
                  if i.val=557 then Block015.word557 else []
                else if i.val=558 then Block015.word558
                else
                  if i.val=559 then Block015.word559 else []
        else if i.val=560 then Block015.word560
        else
          if i.val<581 then
            if i.val<571 then
              if i.val<565 then
                if i.val<563 then
                  if i.val<562 then
                    if i.val=561 then Block015.word561 else []
                  else if i.val=562 then Block015.word562
                  else
                    []
                else if i.val=563 then Block015.word563
                else
                  if i.val=564 then Block015.word564 else []
              else if i.val=565 then Block015.word565
              else
                if i.val<569 then
                  if i.val=566 then Block015.word566 else []
                else if i.val=569 then Block015.word569
                else
                  if i.val=570 then Block016.word570 else []
            else if i.val=571 then Block016.word571
            else
              if i.val<575 then
                if i.val<573 then
                  if i.val=572 then Block016.word572 else []
                else if i.val=573 then Block016.word573
                else
                  if i.val=574 then Block016.word574 else []
              else if i.val=575 then Block016.word575
              else
                if i.val<579 then
                  if i.val=576 then Block016.word576 else []
                else if i.val=579 then Block016.word579
                else
                  if i.val=580 then Block016.word580 else []
          else if i.val=581 then Block016.word581
          else
            if i.val<592 then
              if i.val<587 then
                if i.val<585 then
                  if i.val<583 then
                    if i.val=582 then Block016.word582 else []
                  else if i.val=583 then Block016.word583
                  else
                    []
                else if i.val=585 then Block016.word585
                else
                  if i.val=586 then Block016.word586 else []
              else if i.val=587 then Block016.word587
              else
                if i.val<590 then
                  if i.val=589 then Block016.word589 else []
                else if i.val=590 then Block016.word590
                else
                  if i.val=591 then Block016.word591 else []
            else if i.val=592 then Block016.word592
            else
              if i.val<596 then
                if i.val<594 then
                  if i.val=593 then Block016.word593 else []
                else if i.val=594 then Block016.word594
                else
                  if i.val=595 then Block016.word595 else []
              else if i.val=596 then Block016.word596
              else
                if i.val<598 then
                  if i.val=597 then Block016.word597 else []
                else if i.val=598 then Block016.word598
                else
                  if i.val=599 then Block016.word599 else []
      else if i.val=600 then Block016.word600
      else
        if i.val<641 then
          if i.val<624 then
            if i.val<613 then
              if i.val<609 then
                if i.val<607 then
                  if i.val<606 then
                    if i.val=601 then Block016.word601 else []
                  else if i.val=606 then Block017.word606
                  else
                    []
                else if i.val=607 then Block017.word607
                else
                  if i.val=608 then Block017.word608 else []
              else if i.val=609 then Block017.word609
              else
                if i.val<611 then
                  if i.val=610 then Block017.word610 else []
                else if i.val=611 then Block017.word611
                else
                  if i.val=612 then Block017.word612 else []
            else if i.val=613 then Block017.word613
            else
              if i.val<619 then
                if i.val<615 then
                  if i.val=614 then Block017.word614 else []
                else if i.val=615 then Block017.word615
                else
                  if i.val=617 then Block017.word617 else []
              else if i.val=619 then Block017.word619
              else
                if i.val<621 then
                  if i.val=620 then Block017.word620 else []
                else if i.val=621 then Block017.word621
                else
                  if i.val=622 then Block017.word622 else []
          else if i.val=624 then Block017.word624
          else
            if i.val<633 then
              if i.val<629 then
                if i.val<627 then
                  if i.val<626 then
                    if i.val=625 then Block017.word625 else []
                  else if i.val=626 then Block017.word626
                  else
                    []
                else if i.val=627 then Block017.word627
                else
                  if i.val=628 then Block017.word628 else []
              else if i.val=629 then Block017.word629
              else
                if i.val<631 then
                  if i.val=630 then Block017.word630 else []
                else if i.val=631 then Block017.word631
                else
                  if i.val=632 then Block017.word632 else []
            else if i.val=633 then Block017.word633
            else
              if i.val<637 then
                if i.val<635 then
                  if i.val=634 then Block017.word634 else []
                else if i.val=635 then Block017.word635
                else
                  if i.val=636 then Block017.word636 else []
              else if i.val=637 then Block018.word637
              else
                if i.val<639 then
                  if i.val=638 then Block018.word638 else []
                else if i.val=639 then Block018.word639
                else
                  if i.val=640 then Block018.word640 else []
        else if i.val=641 then Block018.word641
        else
          if i.val<658 then
            if i.val<650 then
              if i.val<646 then
                if i.val<644 then
                  if i.val<643 then
                    if i.val=642 then Block018.word642 else []
                  else if i.val=643 then Block018.word643
                  else
                    []
                else if i.val=644 then Block018.word644
                else
                  if i.val=645 then Block018.word645 else []
              else if i.val=646 then Block018.word646
              else
                if i.val<648 then
                  if i.val=647 then Block018.word647 else []
                else if i.val=648 then Block018.word648
                else
                  if i.val=649 then Block018.word649 else []
            else if i.val=650 then Block018.word650
            else
              if i.val<654 then
                if i.val<652 then
                  if i.val=651 then Block018.word651 else []
                else if i.val=652 then Block018.word652
                else
                  if i.val=653 then Block018.word653 else []
              else if i.val=654 then Block018.word654
              else
                if i.val<656 then
                  if i.val=655 then Block018.word655 else []
                else if i.val=656 then Block018.word656
                else
                  if i.val=657 then Block018.word657 else []
          else if i.val=658 then Block018.word658
          else
            if i.val<666 then
              if i.val<662 then
                if i.val<660 then
                  if i.val=659 then Block018.word659 else []
                else if i.val=660 then Block018.word660
                else
                  if i.val=661 then Block018.word661 else []
              else if i.val=662 then Block018.word662
              else
                if i.val<664 then
                  if i.val=663 then Block018.word663 else []
                else if i.val=664 then Block018.word664
                else
                  if i.val=665 then Block019.word665 else []
            else if i.val=666 then Block019.word666
            else
              if i.val<670 then
                if i.val<668 then
                  if i.val=667 then Block019.word667 else []
                else if i.val=668 then Block019.word668
                else
                  if i.val=669 then Block019.word669 else []
              else if i.val=670 then Block019.word670
              else
                if i.val<672 then
                  if i.val=671 then Block019.word671 else []
                else if i.val=672 then Block019.word672
                else
                  if i.val=673 then Block019.word673 else []

def wideFaces (i : Fin 674) (fs : Faces) (tip : DiskCovering.N25.Lower.B15.NonWheel.PriceModel.Tip) : Bool :=
  (choices i).any (fun q=>decide (q.key=i) && q.light.fires i fs tip)

def wide (i : Fin 674) (t : Core) (tip : DiskCovering.N25.Lower.B15.NonWheel.PriceModel.Tip) : Bool := wideFaces i t.faces tip

theorem allowed {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ}
    {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock} {P : K9.Core.NineCore.Actual.Parameters C}
    {hB : C.boundary.count=15} (S : Source C D P hB) :
    wide S.key S.core S.book.mark=false := by
  cases hit : wide S.key S.core S.book.mark
  · rfl
  obtain ⟨q,_,used⟩ := List.any_eq_true.mp hit
  obtain ⟨id,on⟩ := Bool.and_eq_true_iff.mp used
  exact (rejects S q (of_decide_eq_true id) on).elim

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect
