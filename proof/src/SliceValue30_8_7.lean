import SliceGram

/-! An integer factorization indexed by intersection size. -/
namespace Erdos1020.Slice.Value30_8_7
set_option maxHeartbeats 96000000
set_option maxRecDepth 16384
set_option Elab.async false

def wt : ℕ → ℤ := fun i => ([100000000,0,0,0,0,232833109,15345998470,-744859485723] : List ℤ)[i]?.getD 0

def rows : Factors := [
  (7327533600275240336529825, fun i => ([224,21,-66,-37,108,369,746,1239,1848] : List ℤ)[i]?.getD 0),
  (84440534689223510820233930468718750, fun i => ([-112,35,20,-40,-28,173,680,1610,3080] : List ℤ)[i]?.getD 0),
  (3153207430721961719578843368291450, fun i => ([784,-539,244,208,-764,19,8056,31654,81928] : List ℤ)[i]?.getD 0),
  (2538744298493530274398125, fun i => ([-1568,1617,-1698,1487,252,-7353,18582,192717,737352] : List ℤ)[i]?.getD 0),
  (1212960572370298489362300, fun i => ([1568,-2107,3218,-5457,9588,-12597,-36822,617253,4178328] : List ℤ)[i]?.getD 0),
  (1786354350090313733429092836136200, fun i => ([-280,455,-880,2040,-5712,19380,-77520,271320,5969040] : List ℤ)[i]?.getD 0),
  (3974739039454542597202495781250000, fun i => ([56,-105,240,-680,2448,-11628,77520,-813960,17907120] : List ℤ)[i]?.getD 0) ]

theorem gram_cert : Certificate 30 8 7 wt 23560588269760 35987027200720173470692800000000 14227032743 rows := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem sign : ∀ i : Fin 8, i.val < 7 → 0 ≤ wt i := by decide +kernel

end Erdos1020.Slice.Value30_8_7
#print axioms Erdos1020.Slice.Value30_8_7.gram_cert
