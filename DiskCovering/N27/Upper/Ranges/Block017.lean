module

public import DiskCovering.N27.Upper.Ranges.Block016
meta import DiskCovering.N27.Upper.Ranges.Block016
public import DiskCovering.N27.Upper.RangeData.Block017
meta import DiskCovering.N27.Upper.RangeData.Block017

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block017

def rows : Array IntervalCheckRow.Row := #[
  .mul b1214 b2173 b2176,
  .neg b2176 b2177,
  .add b2175 b2177 b2178,
  .mul b2129 b1214 b2179,
  .mul b2130 b1213 b2180,
  .neg b2180 b2181,
  .add b2179 b2181 b2182,
  .mul b2129 b2174 b2183,
  .mul b2130 b2173 b2184,
  .neg b2184 b2185,
  .add b2183 b2185 b2186,
  .add b189 b368 b2187,
  .neg b141 b2188,
  .add b201 b2188 b2189,
  .add b156 b368 b2190,
  .add b160 b2188 b2191,
  .mul b2187 b2191 b2192,
  .mul b2189 b2190 b2193,
  .neg b2193 b2194,
  .add b2192 b2194 b2195,
  .add b185 b2188 b2196,
  .mul b372 b2189 b2197,
  .mul b2196 b2187 b2198,
  .neg b2198 b2199,
  .add b2197 b2199 b2200,
  .mul b372 b2191 b2201,
  .mul b2196 b2190 b2202,
  .neg b2202 b2203,
  .add b2201 b2203 b2204,
  .add b156 b1805 b2205,
  .add b160 b2109 b2206,
  .mul b1806 b2206 b2207,
  .mul b2149 b2205 b2208,
  .neg b2208 b2209,
  .add b2207 b2209 b2210,
  .add b289 b1419 b2211,
  .add b258 b1417 b2212,
  .add b290 b1419 b2213,
  .mul b1541 b2213 b2214,
  .mul b2211 b2212 b2215,
  .neg b2215 b2216,
  .add b2214 b2216 b2217,
  .add b138 b1417 b2218,
  .add b139 b1419 b2219,
  .mul b1541 b2219 b2220,
  .mul b2211 b2218 b2221,
  .neg b2221 b2222,
  .add b2220 b2222 b2223,
  .add b138 b1021 b2224,
  .add b139 b1023 b2225,
  .mul b1087 b2225 b2226,
  .mul b1102 b2224 b2227,
  .neg b2227 b2228,
  .add b2226 b2228 b2229,
  .add b138 b1111 b2230,
  .add b139 b1113 b2231,
  .mul b1336 b2231 b2232,
  .mul b1337 b2230 b2233,
  .neg b2233 b2234,
  .add b2232 b2234 b2235,
  .mul b1192 b2231 b2236,
  .mul b1204 b2230 b2237,
  .neg b2237 b2238,
  .add b2236 b2238 b2239,
  .add b138 b1304 b2240,
  .add b139 b1306 b2241,
  .mul b1314 b2241 b2242,
  .mul b1315 b2240 b2243,
  .neg b2243 b2244,
  .add b2242 b2244 b2245,
  .mul b2167 b1204 b2246,
  .mul b2168 b1192 b2247,
  .neg b2247 b2248,
  .add b2246 b2248 b2249,
  .mul b2167 b2231 b2250,
  .mul b2168 b2230 b2251,
  .neg b2251 b2252,
  .add b2250 b2252 b2253,
  .add b189 b647 b2254,
  .add b201 b649 b2255,
  .add b138 b647 b2256,
  .add b139 b649 b2257,
  .mul b2254 b2257 b2258,
  .mul b2255 b2256 b2259,
  .neg b2259 b2260,
  .add b2258 b2260 b2261,
  .mul b1427 b2211 b2262,
  .mul b1428 b1541 b2263,
  .neg b2263 b2264,
  .add b2262 b2264 b2265,
  .mul b1427 b2219 b2266,
  .mul b1428 b2218 b2267,
  .neg b2267 b2268,
  .add b2266 b2268 b2269,
  .add b289 b1519 b2270,
  .add b138 b1517 b2271,
  .add b139 b1519 b2272,
  .mul b1575 b2272 b2273,
  .mul b2270 b2271 b2274,
  .neg b2274 b2275,
  .add b2273 b2275 b2276,
  .add b287 b1517 b2277,
  .add b288 b1519 b2278,
  .mul b2277 b2270 b2279,
  .mul b2278 b1575 b2280,
  .neg b2280 b2281,
  .add b2279 b2281 b2282,
  .mul b2277 b2272 b2283,
  .mul b2278 b2271 b2284,
  .neg b2284 b2285,
  .add b2283 b2285 b2286,
  .add b138 b1001 b2287,
  .add b139 b1003 b2288,
  .mul b1011 b2288 b2289,
  .mul b1012 b2287 b2290,
  .neg b2290 b2291,
  .add b2289 b2291 b2292,
  .add b195 b613 b2293,
  .add b196 b615 b2294,
  .add b287 b613 b2295,
  .add b288 b615 b2296,
  .mul b2293 b2296 b2297,
  .mul b2294 b2295 b2298,
  .neg b2298 b2299,
  .add b2297 b2299 b2300,
  .add b105 b613 b2301,
  .add b120 b615 b2302,
  .mul b2293 b2302 b2303]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block017

theorem range2176 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2176 (u2176 z) :=
  Interval.mul (Block017.row_sound (0 : Fin 128)) (range1214 z hz) (range2173 z hz)

theorem range2177 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2177 (u2177 z) :=
  Interval.neg (Block017.row_sound (1 : Fin 128)) (range2176 z hz)

theorem range2178 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2178 (u2178 z) :=
  Interval.add (Block017.row_sound (2 : Fin 128)) (range2175 z hz) (range2177 z hz)

theorem range2179 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2179 (u2179 z) :=
  Interval.mul (Block017.row_sound (3 : Fin 128)) (range2129 z hz) (range1214 z hz)

theorem range2180 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2180 (u2180 z) :=
  Interval.mul (Block017.row_sound (4 : Fin 128)) (range2130 z hz) (range1213 z hz)

theorem range2181 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2181 (u2181 z) :=
  Interval.neg (Block017.row_sound (5 : Fin 128)) (range2180 z hz)

theorem range2182 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2182 (u2182 z) :=
  Interval.add (Block017.row_sound (6 : Fin 128)) (range2179 z hz) (range2181 z hz)

theorem range2183 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2183 (u2183 z) :=
  Interval.mul (Block017.row_sound (7 : Fin 128)) (range2129 z hz) (range2174 z hz)

theorem range2184 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2184 (u2184 z) :=
  Interval.mul (Block017.row_sound (8 : Fin 128)) (range2130 z hz) (range2173 z hz)

theorem range2185 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2185 (u2185 z) :=
  Interval.neg (Block017.row_sound (9 : Fin 128)) (range2184 z hz)

theorem range2186 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2186 (u2186 z) :=
  Interval.add (Block017.row_sound (10 : Fin 128)) (range2183 z hz) (range2185 z hz)

theorem range2187 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2187 (u2187 z) :=
  Interval.add (Block017.row_sound (11 : Fin 128)) (range189 z hz) (range368 z hz)

theorem range2188 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2188 (u2188 z) :=
  Interval.neg (Block017.row_sound (12 : Fin 128)) (range141 z hz)

theorem range2189 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2189 (u2189 z) :=
  Interval.add (Block017.row_sound (13 : Fin 128)) (range201 z hz) (range2188 z hz)

theorem range2190 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2190 (u2190 z) :=
  Interval.add (Block017.row_sound (14 : Fin 128)) (range156 z hz) (range368 z hz)

theorem range2191 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2191 (u2191 z) :=
  Interval.add (Block017.row_sound (15 : Fin 128)) (range160 z hz) (range2188 z hz)

theorem range2192 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2192 (u2192 z) :=
  Interval.mul (Block017.row_sound (16 : Fin 128)) (range2187 z hz) (range2191 z hz)

theorem range2193 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2193 (u2193 z) :=
  Interval.mul (Block017.row_sound (17 : Fin 128)) (range2189 z hz) (range2190 z hz)

theorem range2194 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2194 (u2194 z) :=
  Interval.neg (Block017.row_sound (18 : Fin 128)) (range2193 z hz)

theorem range2195 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2195 (u2195 z) :=
  Interval.add (Block017.row_sound (19 : Fin 128)) (range2192 z hz) (range2194 z hz)

theorem range2196 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2196 (u2196 z) :=
  Interval.add (Block017.row_sound (20 : Fin 128)) (range185 z hz) (range2188 z hz)

theorem range2197 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2197 (u2197 z) :=
  Interval.mul (Block017.row_sound (21 : Fin 128)) (range372 z hz) (range2189 z hz)

theorem range2198 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2198 (u2198 z) :=
  Interval.mul (Block017.row_sound (22 : Fin 128)) (range2196 z hz) (range2187 z hz)

theorem range2199 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2199 (u2199 z) :=
  Interval.neg (Block017.row_sound (23 : Fin 128)) (range2198 z hz)

theorem range2200 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2200 (u2200 z) :=
  Interval.add (Block017.row_sound (24 : Fin 128)) (range2197 z hz) (range2199 z hz)

theorem range2201 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2201 (u2201 z) :=
  Interval.mul (Block017.row_sound (25 : Fin 128)) (range372 z hz) (range2191 z hz)

theorem range2202 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2202 (u2202 z) :=
  Interval.mul (Block017.row_sound (26 : Fin 128)) (range2196 z hz) (range2190 z hz)

theorem range2203 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2203 (u2203 z) :=
  Interval.neg (Block017.row_sound (27 : Fin 128)) (range2202 z hz)

theorem range2204 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2204 (u2204 z) :=
  Interval.add (Block017.row_sound (28 : Fin 128)) (range2201 z hz) (range2203 z hz)

theorem range2205 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2205 (u2205 z) :=
  Interval.add (Block017.row_sound (29 : Fin 128)) (range156 z hz) (range1805 z hz)

theorem range2206 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2206 (u2206 z) :=
  Interval.add (Block017.row_sound (30 : Fin 128)) (range160 z hz) (range2109 z hz)

theorem range2207 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2207 (u2207 z) :=
  Interval.mul (Block017.row_sound (31 : Fin 128)) (range1806 z hz) (range2206 z hz)

theorem range2208 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2208 (u2208 z) :=
  Interval.mul (Block017.row_sound (32 : Fin 128)) (range2149 z hz) (range2205 z hz)

theorem range2209 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2209 (u2209 z) :=
  Interval.neg (Block017.row_sound (33 : Fin 128)) (range2208 z hz)

theorem range2210 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2210 (u2210 z) :=
  Interval.add (Block017.row_sound (34 : Fin 128)) (range2207 z hz) (range2209 z hz)

theorem range2211 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2211 (u2211 z) :=
  Interval.add (Block017.row_sound (35 : Fin 128)) (range289 z hz) (range1419 z hz)

theorem range2212 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2212 (u2212 z) :=
  Interval.add (Block017.row_sound (36 : Fin 128)) (range258 z hz) (range1417 z hz)

theorem range2213 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2213 (u2213 z) :=
  Interval.add (Block017.row_sound (37 : Fin 128)) (range290 z hz) (range1419 z hz)

theorem range2214 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2214 (u2214 z) :=
  Interval.mul (Block017.row_sound (38 : Fin 128)) (range1541 z hz) (range2213 z hz)

theorem range2215 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2215 (u2215 z) :=
  Interval.mul (Block017.row_sound (39 : Fin 128)) (range2211 z hz) (range2212 z hz)

theorem range2216 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2216 (u2216 z) :=
  Interval.neg (Block017.row_sound (40 : Fin 128)) (range2215 z hz)

theorem range2217 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2217 (u2217 z) :=
  Interval.add (Block017.row_sound (41 : Fin 128)) (range2214 z hz) (range2216 z hz)

theorem range2218 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2218 (u2218 z) :=
  Interval.add (Block017.row_sound (42 : Fin 128)) (range138 z hz) (range1417 z hz)

theorem range2219 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2219 (u2219 z) :=
  Interval.add (Block017.row_sound (43 : Fin 128)) (range139 z hz) (range1419 z hz)

theorem range2220 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2220 (u2220 z) :=
  Interval.mul (Block017.row_sound (44 : Fin 128)) (range1541 z hz) (range2219 z hz)

theorem range2221 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2221 (u2221 z) :=
  Interval.mul (Block017.row_sound (45 : Fin 128)) (range2211 z hz) (range2218 z hz)

theorem range2222 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2222 (u2222 z) :=
  Interval.neg (Block017.row_sound (46 : Fin 128)) (range2221 z hz)

theorem range2223 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2223 (u2223 z) :=
  Interval.add (Block017.row_sound (47 : Fin 128)) (range2220 z hz) (range2222 z hz)

theorem range2224 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2224 (u2224 z) :=
  Interval.add (Block017.row_sound (48 : Fin 128)) (range138 z hz) (range1021 z hz)

theorem range2225 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2225 (u2225 z) :=
  Interval.add (Block017.row_sound (49 : Fin 128)) (range139 z hz) (range1023 z hz)

theorem range2226 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2226 (u2226 z) :=
  Interval.mul (Block017.row_sound (50 : Fin 128)) (range1087 z hz) (range2225 z hz)

theorem range2227 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2227 (u2227 z) :=
  Interval.mul (Block017.row_sound (51 : Fin 128)) (range1102 z hz) (range2224 z hz)

theorem range2228 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2228 (u2228 z) :=
  Interval.neg (Block017.row_sound (52 : Fin 128)) (range2227 z hz)

theorem range2229 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2229 (u2229 z) :=
  Interval.add (Block017.row_sound (53 : Fin 128)) (range2226 z hz) (range2228 z hz)

theorem range2230 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2230 (u2230 z) :=
  Interval.add (Block017.row_sound (54 : Fin 128)) (range138 z hz) (range1111 z hz)

theorem range2231 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2231 (u2231 z) :=
  Interval.add (Block017.row_sound (55 : Fin 128)) (range139 z hz) (range1113 z hz)

theorem range2232 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2232 (u2232 z) :=
  Interval.mul (Block017.row_sound (56 : Fin 128)) (range1336 z hz) (range2231 z hz)

theorem range2233 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2233 (u2233 z) :=
  Interval.mul (Block017.row_sound (57 : Fin 128)) (range1337 z hz) (range2230 z hz)

theorem range2234 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2234 (u2234 z) :=
  Interval.neg (Block017.row_sound (58 : Fin 128)) (range2233 z hz)

theorem range2235 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2235 (u2235 z) :=
  Interval.add (Block017.row_sound (59 : Fin 128)) (range2232 z hz) (range2234 z hz)

theorem range2236 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2236 (u2236 z) :=
  Interval.mul (Block017.row_sound (60 : Fin 128)) (range1192 z hz) (range2231 z hz)

theorem range2237 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2237 (u2237 z) :=
  Interval.mul (Block017.row_sound (61 : Fin 128)) (range1204 z hz) (range2230 z hz)

theorem range2238 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2238 (u2238 z) :=
  Interval.neg (Block017.row_sound (62 : Fin 128)) (range2237 z hz)

theorem range2239 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2239 (u2239 z) :=
  Interval.add (Block017.row_sound (63 : Fin 128)) (range2236 z hz) (range2238 z hz)

theorem range2240 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2240 (u2240 z) :=
  Interval.add (Block017.row_sound (64 : Fin 128)) (range138 z hz) (range1304 z hz)

theorem range2241 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2241 (u2241 z) :=
  Interval.add (Block017.row_sound (65 : Fin 128)) (range139 z hz) (range1306 z hz)

theorem range2242 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2242 (u2242 z) :=
  Interval.mul (Block017.row_sound (66 : Fin 128)) (range1314 z hz) (range2241 z hz)

theorem range2243 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2243 (u2243 z) :=
  Interval.mul (Block017.row_sound (67 : Fin 128)) (range1315 z hz) (range2240 z hz)

theorem range2244 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2244 (u2244 z) :=
  Interval.neg (Block017.row_sound (68 : Fin 128)) (range2243 z hz)

theorem range2245 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2245 (u2245 z) :=
  Interval.add (Block017.row_sound (69 : Fin 128)) (range2242 z hz) (range2244 z hz)

theorem range2246 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2246 (u2246 z) :=
  Interval.mul (Block017.row_sound (70 : Fin 128)) (range2167 z hz) (range1204 z hz)

theorem range2247 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2247 (u2247 z) :=
  Interval.mul (Block017.row_sound (71 : Fin 128)) (range2168 z hz) (range1192 z hz)

theorem range2248 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2248 (u2248 z) :=
  Interval.neg (Block017.row_sound (72 : Fin 128)) (range2247 z hz)

theorem range2249 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2249 (u2249 z) :=
  Interval.add (Block017.row_sound (73 : Fin 128)) (range2246 z hz) (range2248 z hz)

theorem range2250 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2250 (u2250 z) :=
  Interval.mul (Block017.row_sound (74 : Fin 128)) (range2167 z hz) (range2231 z hz)

theorem range2251 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2251 (u2251 z) :=
  Interval.mul (Block017.row_sound (75 : Fin 128)) (range2168 z hz) (range2230 z hz)

theorem range2252 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2252 (u2252 z) :=
  Interval.neg (Block017.row_sound (76 : Fin 128)) (range2251 z hz)

theorem range2253 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2253 (u2253 z) :=
  Interval.add (Block017.row_sound (77 : Fin 128)) (range2250 z hz) (range2252 z hz)

theorem range2254 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2254 (u2254 z) :=
  Interval.add (Block017.row_sound (78 : Fin 128)) (range189 z hz) (range647 z hz)

theorem range2255 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2255 (u2255 z) :=
  Interval.add (Block017.row_sound (79 : Fin 128)) (range201 z hz) (range649 z hz)

theorem range2256 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2256 (u2256 z) :=
  Interval.add (Block017.row_sound (80 : Fin 128)) (range138 z hz) (range647 z hz)

theorem range2257 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2257 (u2257 z) :=
  Interval.add (Block017.row_sound (81 : Fin 128)) (range139 z hz) (range649 z hz)

theorem range2258 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2258 (u2258 z) :=
  Interval.mul (Block017.row_sound (82 : Fin 128)) (range2254 z hz) (range2257 z hz)

theorem range2259 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2259 (u2259 z) :=
  Interval.mul (Block017.row_sound (83 : Fin 128)) (range2255 z hz) (range2256 z hz)

theorem range2260 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2260 (u2260 z) :=
  Interval.neg (Block017.row_sound (84 : Fin 128)) (range2259 z hz)

theorem range2261 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2261 (u2261 z) :=
  Interval.add (Block017.row_sound (85 : Fin 128)) (range2258 z hz) (range2260 z hz)

theorem range2262 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2262 (u2262 z) :=
  Interval.mul (Block017.row_sound (86 : Fin 128)) (range1427 z hz) (range2211 z hz)

theorem range2263 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2263 (u2263 z) :=
  Interval.mul (Block017.row_sound (87 : Fin 128)) (range1428 z hz) (range1541 z hz)

theorem range2264 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2264 (u2264 z) :=
  Interval.neg (Block017.row_sound (88 : Fin 128)) (range2263 z hz)

theorem range2265 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2265 (u2265 z) :=
  Interval.add (Block017.row_sound (89 : Fin 128)) (range2262 z hz) (range2264 z hz)

theorem range2266 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2266 (u2266 z) :=
  Interval.mul (Block017.row_sound (90 : Fin 128)) (range1427 z hz) (range2219 z hz)

theorem range2267 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2267 (u2267 z) :=
  Interval.mul (Block017.row_sound (91 : Fin 128)) (range1428 z hz) (range2218 z hz)

theorem range2268 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2268 (u2268 z) :=
  Interval.neg (Block017.row_sound (92 : Fin 128)) (range2267 z hz)

theorem range2269 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2269 (u2269 z) :=
  Interval.add (Block017.row_sound (93 : Fin 128)) (range2266 z hz) (range2268 z hz)

theorem range2270 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2270 (u2270 z) :=
  Interval.add (Block017.row_sound (94 : Fin 128)) (range289 z hz) (range1519 z hz)

theorem range2271 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2271 (u2271 z) :=
  Interval.add (Block017.row_sound (95 : Fin 128)) (range138 z hz) (range1517 z hz)

theorem range2272 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2272 (u2272 z) :=
  Interval.add (Block017.row_sound (96 : Fin 128)) (range139 z hz) (range1519 z hz)

theorem range2273 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2273 (u2273 z) :=
  Interval.mul (Block017.row_sound (97 : Fin 128)) (range1575 z hz) (range2272 z hz)

theorem range2274 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2274 (u2274 z) :=
  Interval.mul (Block017.row_sound (98 : Fin 128)) (range2270 z hz) (range2271 z hz)

theorem range2275 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2275 (u2275 z) :=
  Interval.neg (Block017.row_sound (99 : Fin 128)) (range2274 z hz)

theorem range2276 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2276 (u2276 z) :=
  Interval.add (Block017.row_sound (100 : Fin 128)) (range2273 z hz) (range2275 z hz)

theorem range2277 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2277 (u2277 z) :=
  Interval.add (Block017.row_sound (101 : Fin 128)) (range287 z hz) (range1517 z hz)

theorem range2278 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2278 (u2278 z) :=
  Interval.add (Block017.row_sound (102 : Fin 128)) (range288 z hz) (range1519 z hz)

theorem range2279 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2279 (u2279 z) :=
  Interval.mul (Block017.row_sound (103 : Fin 128)) (range2277 z hz) (range2270 z hz)

theorem range2280 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2280 (u2280 z) :=
  Interval.mul (Block017.row_sound (104 : Fin 128)) (range2278 z hz) (range1575 z hz)

theorem range2281 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2281 (u2281 z) :=
  Interval.neg (Block017.row_sound (105 : Fin 128)) (range2280 z hz)

theorem range2282 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2282 (u2282 z) :=
  Interval.add (Block017.row_sound (106 : Fin 128)) (range2279 z hz) (range2281 z hz)

theorem range2283 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2283 (u2283 z) :=
  Interval.mul (Block017.row_sound (107 : Fin 128)) (range2277 z hz) (range2272 z hz)

theorem range2284 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2284 (u2284 z) :=
  Interval.mul (Block017.row_sound (108 : Fin 128)) (range2278 z hz) (range2271 z hz)

theorem range2285 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2285 (u2285 z) :=
  Interval.neg (Block017.row_sound (109 : Fin 128)) (range2284 z hz)

theorem range2286 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2286 (u2286 z) :=
  Interval.add (Block017.row_sound (110 : Fin 128)) (range2283 z hz) (range2285 z hz)

theorem range2287 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2287 (u2287 z) :=
  Interval.add (Block017.row_sound (111 : Fin 128)) (range138 z hz) (range1001 z hz)

theorem range2288 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2288 (u2288 z) :=
  Interval.add (Block017.row_sound (112 : Fin 128)) (range139 z hz) (range1003 z hz)

theorem range2289 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2289 (u2289 z) :=
  Interval.mul (Block017.row_sound (113 : Fin 128)) (range1011 z hz) (range2288 z hz)

theorem range2290 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2290 (u2290 z) :=
  Interval.mul (Block017.row_sound (114 : Fin 128)) (range1012 z hz) (range2287 z hz)

theorem range2291 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2291 (u2291 z) :=
  Interval.neg (Block017.row_sound (115 : Fin 128)) (range2290 z hz)

theorem range2292 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2292 (u2292 z) :=
  Interval.add (Block017.row_sound (116 : Fin 128)) (range2289 z hz) (range2291 z hz)

theorem range2293 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2293 (u2293 z) :=
  Interval.add (Block017.row_sound (117 : Fin 128)) (range195 z hz) (range613 z hz)

theorem range2294 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2294 (u2294 z) :=
  Interval.add (Block017.row_sound (118 : Fin 128)) (range196 z hz) (range615 z hz)

theorem range2295 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2295 (u2295 z) :=
  Interval.add (Block017.row_sound (119 : Fin 128)) (range287 z hz) (range613 z hz)

theorem range2296 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2296 (u2296 z) :=
  Interval.add (Block017.row_sound (120 : Fin 128)) (range288 z hz) (range615 z hz)

theorem range2297 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2297 (u2297 z) :=
  Interval.mul (Block017.row_sound (121 : Fin 128)) (range2293 z hz) (range2296 z hz)

theorem range2298 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2298 (u2298 z) :=
  Interval.mul (Block017.row_sound (122 : Fin 128)) (range2294 z hz) (range2295 z hz)

theorem range2299 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2299 (u2299 z) :=
  Interval.neg (Block017.row_sound (123 : Fin 128)) (range2298 z hz)

theorem range2300 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2300 (u2300 z) :=
  Interval.add (Block017.row_sound (124 : Fin 128)) (range2297 z hz) (range2299 z hz)

theorem range2301 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2301 (u2301 z) :=
  Interval.add (Block017.row_sound (125 : Fin 128)) (range105 z hz) (range613 z hz)

theorem range2302 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2302 (u2302 z) :=
  Interval.add (Block017.row_sound (126 : Fin 128)) (range120 z hz) (range615 z hz)

theorem range2303 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2303 (u2303 z) :=
  Interval.mul (Block017.row_sound (127 : Fin 128)) (range2293 z hz) (range2302 z hz)

end DiskCovering.N27.Upper.Circuit
