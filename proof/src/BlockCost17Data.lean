import ProfileSplit

namespace Erdos1020.Block.At69
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

def blocks (x : Fin 69) : Fin 3 :=
  if x.val < 23 then 0 else if x.val < 46 then 1 else 2

theorem ordered : Monotone blocks := by
  intro x y le
  simp only [blocks]
  split_ifs <;> omega

def samples : Packet 69 := [
  (76418,⟨23,24,25,46,26,27,28⟩),
  (4363563,⟨0,23,24,46,47,48,49⟩),
  (1815379,⟨0,1,2,23,24,25,26⟩),
  (2537990,⟨0,1,2,23,46,47,48⟩)]

theorem ready : valid blocks samples = true := by decide +kernel

def key (p : Profile 3) : ℕ := ((p 0)*18+p 1)*18+p 2

def flow0 (v : ℕ) : ℕ :=
  if v < 442 then (if v < 153 then (if v < 119 then (if v < 102 then (if v = 85 then 6324996672322004 else 0) else (if v = 102 then 20116660517944796 else 0)) else (if v < 136 then (if v = 119 then 49125898982268408 else 0) else (if v = 136 then 78579117222819408 else 0))) else (if v < 187 then (if v < 170 then (if v = 153 then 81048617155487600 else 0) else (if v = 170 then 50167294880347448 else 0)) else (if v < 306 then (if v = 187 then 156758016888081 else 0) else (if v < 425 then (if v = 306 then 100947000000 else 0) else (if v = 425 then 495977027910642240 else 0))))) else (if v < 1071 then (if v < 476 then (if v < 459 then (if v = 442 then 643812553044068224 else 0) else (if v = 459 then 757585250451142656 else 0)) else (if v < 748 then (if v = 476 then 434844049162358080 else 0) else (if v < 782 then (if v = 748 then 3562067812333783040 else 0) else (if v = 782 then 3702986974693878784 else 0)))) else (if v < 1411 then (if v < 1105 then (if v = 1071 then 9696507411044866048 else 0) else (if v = 1105 then 784062146013223424 else 0)) else (if v < 1428 then (if v = 1411 then 4108583140928551936 else 0) else (if v < 1717 then (if v = 1428 then 3341631446633191936 else 0) else (if v = 1717 then 1937039475449803520 else 0)))))

def flow1 (v : ℕ) : ℕ :=
  if v < 867 then (if v < 510 then (if v < 255 then (if v < 187 then (if v < 51 then (if v < 34 then (if v = 17 then 100947000000 else 0) else (if v = 34 then 5518003351482 else 0)) else (if v < 68 then (if v = 51 then 94020422069643 else 0) else (if v = 68 then 984332787827592 else 0))) else (if v < 221 then (if v < 204 then (if v = 187 then 13087301123325108 else 0) else (if v = 204 then 8411509381875085 else 0)) else (if v < 238 then (if v = 221 then 2822242673595438 else 0) else (if v = 238 then 558810443202662 else 0)))) else (if v < 374 then (if v < 340 then (if v < 272 then (if v = 255 then 63467974542189 else 0) else (if v = 272 then 3018167241086 else 0)) else (if v < 357 then (if v = 340 then 5338860593182 else 0) else (if v = 357 then 168455503548535 else 0))) else (if v < 408 then (if v < 391 then (if v = 374 then 2706279713826672 else 0) else (if v = 391 then 29751341632863336 else 0)) else (if v < 476 then (if v = 408 then 149412868492673152 else 0) else (if v < 493 then (if v = 476 then 88862759040898368 else 0) else (if v = 493 then 217897153140842368 else 0)))))) else (if v < 697 then (if v < 578 then (if v < 544 then (if v < 527 then (if v = 510 then 142944837874541808 else 0) else (if v = 527 then 53077946751217880 else 0)) else (if v < 561 then (if v = 544 then 12019091491061984 else 0) else (if v = 561 then 1614471155771576 else 0))) else (if v < 663 then (if v < 595 then (if v = 578 then 115382195132606 else 0) else (if v = 595 then 2917220241086 else 0)) else (if v < 680 then (if v = 663 then 70882311797233 else 0) else (if v = 680 then 2313732044998670 else 0)))) else (if v < 782 then (if v < 731 then (if v < 714 then (if v = 697 then 30172403830556164 else 0) else (if v = 714 then 210470785551681632 else 0)) else (if v < 765 then (if v = 731 then 1382890509080739840 else 0) else (if v = 765 then 2855848159361587712 else 0))) else (if v < 816 then (if v < 799 then (if v = 782 then 1157945908009030912 else 0) else (if v = 799 then 1464167916905629952 else 0)) else (if v < 833 then (if v = 816 then 928268750705981568 else 0) else (if v < 850 then (if v = 833 then 363746854496549632 else 0) else (if v = 850 then 90693987665034768 else 0))))))) else (if v < 1326 then (if v < 1088 then (if v < 1003 then (if v < 901 then (if v < 884 then (if v = 867 then 13896902655705730 else 0) else (if v = 884 then 1174850052182086 else 0)) else (if v < 986 then (if v = 901 then 40947716242538 else 0) else (if v = 986 then 617113089845087 else 0))) else (if v < 1037 then (if v < 1020 then (if v = 1003 then 16122475857838336 else 0) else (if v = 1020 then 167258472329067456 else 0)) else (if v < 1054 then (if v = 1037 then 917359140354645376 else 0) else (if v = 1054 then 6546678912675957760 else 0)))) else (if v < 1156 then (if v < 1122 then (if v < 1105 then (if v = 1088 then 5910395431546892288 else 0) else (if v = 1105 then 4725982690096010240 else 0)) else (if v < 1139 then (if v = 1122 then 2691076510526819840 else 0) else (if v = 1139 then 987708829723942912 else 0))) else (if v < 1190 then (if v < 1173 then (if v = 1156 then 238608975575623456 else 0) else (if v = 1173 then 38013488304065984 else 0)) else (if v < 1207 then (if v = 1190 then 3711010075180076 else 0) else (if v < 1309 then (if v = 1207 then 164550588777482 else 0) else (if v = 1309 then 3023750460625561 else 0)))))) else (if v < 1666 then (if v < 1394 then (if v < 1360 then (if v < 1343 then (if v = 1326 then 62187359072896368 else 0) else (if v = 1343 then 496908487035843008 else 0)) else (if v < 1377 then (if v = 1360 then 2020254754962055680 else 0) else (if v = 1377 then 14241978207615248384 else 0))) else (if v < 1428 then (if v < 1411 then (if v = 1394 then 15295993297572478976 else 0) else (if v = 1411 then 9378307504312010752 else 0)) else (if v < 1632 then (if v = 1428 then 2007585677803897600 else 0) else (if v < 1649 then (if v = 1632 then 8661583207557135 else 0) else (if v = 1649 then 134937959866079376 else 0))))) else (if v < 1972 then (if v < 1700 then (if v < 1683 then (if v = 1666 then 767577169902254592 else 0) else (if v = 1683 then 1925884632216122880 else 0)) else (if v < 1955 then (if v = 1700 then 1573751682326555904 else 0) else (if v = 1955 then 14299117955491956 else 0))) else (if v < 2006 then (if v < 1989 then (if v = 1972 then 153958336323806336 else 0) else (if v = 1989 then 484243459756575616 else 0)) else (if v < 2278 then (if v = 2006 then 57630289742646368 else 0) else (if v < 2295 then (if v = 2278 then 12344101565994080 else 0) else (if v = 2295 then 70248690656288544 else 0)))))))

def routing (i : Fin 2) (p : Profile 3) : ℕ :=
  if i.val = 0 then flow0 (key p) else flow1 (key p)

theorem base_price : price samples * 450345758144436 = 3960047872379376300600 := by decide +kernel

def fee := excess blocks samples routing 1000000

end Erdos1020.Block.At69
#print axioms Erdos1020.Block.At69.ready
