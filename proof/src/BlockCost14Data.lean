import ProfileSplit

namespace Erdos1020.Block.At57
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

def blocks (x : Fin 57) : Fin 3 :=
  if x.val < 19 then 0 else if x.val < 38 then 1 else 2

theorem ordered : Monotone blocks := by
  intro x y le
  simp only [blocks]
  split_ifs <;> omega

def samples : Packet 57 := [
  (312050,⟨19,20,21,38,22,23,24⟩),
  (4045808,⟨0,19,20,38,39,40,41⟩),
  (2126411,⟨0,1,2,19,20,21,22⟩),
  (2221075,⟨0,1,2,19,38,39,40⟩)]

theorem ready : valid blocks samples = true := by decide +kernel

def key (p : Profile 3) : ℕ := ((p 0)*15+p 1)*15+p 2

def flow0 (v : ℕ) : ℕ :=
  if v < 364 then (if v < 126 then (if v < 98 then (if v < 84 then (if v = 70 then 187726307971557 else 0) else (if v = 84 then 346957690861495 else 0)) else (if v < 112 then (if v = 98 then 494308788116772 else 0) else (if v = 112 then 413187137698282 else 0))) else (if v < 308 then (if v < 280 then (if v = 126 then 148956560042112 else 0) else (if v = 280 then 826610470259204 else 0)) else (if v < 322 then (if v = 308 then 5116273728042278 else 0) else (if v = 322 then 949214865292511 else 0)))) else (if v < 700 then (if v < 518 then (if v < 490 then (if v = 364 then 2582991564981022 else 0) else (if v = 490 then 1564148090220076 else 0)) else (if v < 532 then (if v = 518 then 12799360850657360 else 0) else (if v = 532 then 4919914105236878 else 0))) else (if v < 966 then (if v < 742 then (if v = 700 then 1906420779088598 else 0) else (if v = 742 then 13126820581528306 else 0)) else (if v < 1372 then (if v = 966 then 2463276547251358 else 0) else (if v = 1372 then 19614789681862 else 0))))

def flow1 (v : ℕ) : ℕ :=
  if v < 532 then (if v < 266 then (if v < 154 then (if v < 56 then (if v < 28 then (if v = 14 then 8954354795 else 0) else (if v < 42 then (if v = 28 then 349718555296 else 0) else (if v = 42 then 5348775894024 else 0))) else (if v < 126 then (if v = 56 then 41585335621616 else 0) else (if v < 140 then (if v = 126 then 29342868401244 else 0) else (if v = 140 then 40717515271017 else 0)))) else (if v < 196 then (if v < 168 then (if v = 154 then 15040736943320 else 0) else (if v < 182 then (if v = 168 then 2734646631019 else 0) else (if v = 182 then 240014141569 else 0))) else (if v < 238 then (if v = 196 then 7576610464 else 0) else (if v < 252 then (if v = 238 then 288253899420 else 0) else (if v = 252 then 9024679602903 else 0))))) else (if v < 378 then (if v < 336 then (if v < 294 then (if v = 266 then 106432254988416 else 0) else (if v < 322 then (if v = 294 then 1935324051086631 else 0) else (if v = 322 then 1984355317343960 else 0))) else (if v < 350 then (if v = 336 then 3226068790157940 else 0) else (if v < 364 then (if v = 350 then 3131560116428729 else 0) else (if v = 364 then 208473837124166 else 0)))) else (if v < 462 then (if v < 392 then (if v = 378 then 43045542130430 else 0) else (if v < 406 then (if v = 392 then 4567149307183 else 0) else (if v = 406 then 188394422322 else 0))) else (if v < 476 then (if v = 462 then 3446007077195 else 0) else (if v < 504 then (if v = 476 then 82445353607243 else 0) else (if v = 504 then 2569236812206847 else 0)))))) else (if v < 812 then (if v < 686 then (if v < 588 then (if v < 546 then (if v = 532 then 869291862042875 else 0) else (if v < 574 then (if v = 546 then 1886488991383879 else 0) else (if v = 574 then 844120636286705 else 0))) else (if v < 602 then (if v = 588 then 167393659335125 else 0) else (if v < 616 then (if v = 602 then 19799284384799 else 0) else (if v = 616 then 1059010494406 else 0)))) else (if v < 742 then (if v < 714 then (if v = 686 then 19074445175513 else 0) else (if v < 728 then (if v = 714 then 1873359546058304 else 0) else (if v = 728 then 19174593063063212 else 0))) else (if v < 756 then (if v = 742 then 14324851485962908 else 0) else (if v < 770 then (if v = 756 then 10751978365721380 else 0) else (if v = 770 then 3539998112219074 else 0))))) else (if v < 966 then (if v < 924 then (if v < 826 then (if v = 812 then 414091909184960 else 0) else (if v < 910 then (if v = 826 then 506251955104134 else 0) else (if v = 910 then 1958512838011248 else 0))) else (if v < 938 then (if v = 924 then 2570039031898994 else 0) else (if v < 952 then (if v = 938 then 4597441791111966 else 0) else (if v = 952 then 18365914887421224 else 0)))) else (if v < 1162 then (if v < 1134 then (if v = 966 then 9057852728829446 else 0) else (if v < 1148 then (if v = 1134 then 64186456229919 else 0) else (if v = 1148 then 489197556752396 else 0))) else (if v < 1218 then (if v = 1162 then 511391712127845 else 0) else (if v < 1358 then (if v = 1218 then 26372019159704100 else 0) else (if v = 1358 then 15376880280364 else 0))))))

def routing (i : Fin 2) (p : Profile 3) : ℕ :=
  if i.val = 0 then flow0 (key p) else flow1 (key p)

theorem base_price : price samples * 544920990052 = 4743724671223237888 := by decide +kernel

def fee := excess blocks samples routing 1000000

end Erdos1020.Block.At57
#print axioms Erdos1020.Block.At57.ready
