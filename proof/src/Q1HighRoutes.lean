import TransitSound
import Q1HighTransit
namespace EMC.U.Q1High
open Assembly.Transit
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 5000000

def ledgers : List Ledger := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76, t77, t78, t79, t80, t81, t82, t83, t84, t85, t86, t87, t88, t89, t90, t91, t92, t93, t94, t95, t96, t97, t98, t99, t100, t101, t102, t103, t104, t105, t106, t107, t108, t109, t110, t111, t112, t113, t114, t115, t116, t117, t118, t119, t120, t121, t122, t123, t124, t125, t126, t127, t128, t129, t130, t131, t132, t133, t134, t135, t136, t137, t138, t139, t140, t141, t142, t143, t144, t145, t146]
def payload : List (List Nat) := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133, x134, x135, x136, x137, x138, x139, x140, x141, x142, x143, x144, x145, x146]
theorem traced : Audited cert.columns payload ledgers :=
    Audited.cons aud0 (
    Audited.cons aud1 (
    Audited.cons aud2 (
    Audited.cons aud3 (
    Audited.cons aud4 (
    Audited.cons aud5 (
    Audited.cons aud6 (
    Audited.cons aud7 (
    Audited.cons aud8 (
    Audited.cons aud9 (
    Audited.cons aud10 (
    Audited.cons aud11 (
    Audited.cons aud12 (
    Audited.cons aud13 (
    Audited.cons aud14 (
    Audited.cons aud15 (
    Audited.cons aud16 (
    Audited.cons aud17 (
    Audited.cons aud18 (
    Audited.cons aud19 (
    Audited.cons aud20 (
    Audited.cons aud21 (
    Audited.cons aud22 (
    Audited.cons aud23 (
    Audited.cons aud24 (
    Audited.cons aud25 (
    Audited.cons aud26 (
    Audited.cons aud27 (
    Audited.cons aud28 (
    Audited.cons aud29 (
    Audited.cons aud30 (
    Audited.cons aud31 (
    Audited.cons aud32 (
    Audited.cons aud33 (
    Audited.cons aud34 (
    Audited.cons aud35 (
    Audited.cons aud36 (
    Audited.cons aud37 (
    Audited.cons aud38 (
    Audited.cons aud39 (
    Audited.cons aud40 (
    Audited.cons aud41 (
    Audited.cons aud42 (
    Audited.cons aud43 (
    Audited.cons aud44 (
    Audited.cons aud45 (
    Audited.cons aud46 (
    Audited.cons aud47 (
    Audited.cons aud48 (
    Audited.cons aud49 (
    Audited.cons aud50 (
    Audited.cons aud51 (
    Audited.cons aud52 (
    Audited.cons aud53 (
    Audited.cons aud54 (
    Audited.cons aud55 (
    Audited.cons aud56 (
    Audited.cons aud57 (
    Audited.cons aud58 (
    Audited.cons aud59 (
    Audited.cons aud60 (
    Audited.cons aud61 (
    Audited.cons aud62 (
    Audited.cons aud63 (
    Audited.cons aud64 (
    Audited.cons aud65 (
    Audited.cons aud66 (
    Audited.cons aud67 (
    Audited.cons aud68 (
    Audited.cons aud69 (
    Audited.cons aud70 (
    Audited.cons aud71 (
    Audited.cons aud72 (
    Audited.cons aud73 (
    Audited.cons aud74 (
    Audited.cons aud75 (
    Audited.cons aud76 (
    Audited.cons aud77 (
    Audited.cons aud78 (
    Audited.cons aud79 (
    Audited.cons aud80 (
    Audited.cons aud81 (
    Audited.cons aud82 (
    Audited.cons aud83 (
    Audited.cons aud84 (
    Audited.cons aud85 (
    Audited.cons aud86 (
    Audited.cons aud87 (
    Audited.cons aud88 (
    Audited.cons aud89 (
    Audited.cons aud90 (
    Audited.cons aud91 (
    Audited.cons aud92 (
    Audited.cons aud93 (
    Audited.cons aud94 (
    Audited.cons aud95 (
    Audited.cons aud96 (
    Audited.cons aud97 (
    Audited.cons aud98 (
    Audited.cons aud99 (
    Audited.cons aud100 (
    Audited.cons aud101 (
    Audited.cons aud102 (
    Audited.cons aud103 (
    Audited.cons aud104 (
    Audited.cons aud105 (
    Audited.cons aud106 (
    Audited.cons aud107 (
    Audited.cons aud108 (
    Audited.cons aud109 (
    Audited.cons aud110 (
    Audited.cons aud111 (
    Audited.cons aud112 (
    Audited.cons aud113 (
    Audited.cons aud114 (
    Audited.cons aud115 (
    Audited.cons aud116 (
    Audited.cons aud117 (
    Audited.cons aud118 (
    Audited.cons aud119 (
    Audited.cons aud120 (
    Audited.cons aud121 (
    Audited.cons aud122 (
    Audited.cons aud123 (
    Audited.cons aud124 (
    Audited.cons aud125 (
    Audited.cons aud126 (
    Audited.cons aud127 (
    Audited.cons aud128 (
    Audited.cons aud129 (
    Audited.cons aud130 (
    Audited.cons aud131 (
    Audited.cons aud132 (
    Audited.cons aud133 (
    Audited.cons aud134 (
    Audited.cons aud135 (
    Audited.cons aud136 (
    Audited.cons aud137 (
    Audited.cons aud138 (
    Audited.cons aud139 (
    Audited.cons aud140 (
    Audited.cons aud141 (
    Audited.cons aud142 (
    Audited.cons aud143 (
    Audited.cons aud144 (
    Audited.cons aud145 (
    Audited.cons aud146 (Audited.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem joint0 : Assembly.Transit.same ledgers 0 = true := by decide +kernel
theorem joint1 : Assembly.Transit.same ledgers 1 = true := by decide +kernel
theorem joint2 : Assembly.Transit.same ledgers 2 = true := by decide +kernel
theorem joint3 : Assembly.Transit.same ledgers 3 = true := by decide +kernel
theorem joint4 : Assembly.Transit.same ledgers 4 = true := by decide +kernel
theorem joint5 : Assembly.Transit.same ledgers 5 = true := by decide +kernel
theorem joint6 : Assembly.Transit.same ledgers 6 = true := by decide +kernel
theorem joint7 : Assembly.Transit.same ledgers 7 = true := by decide +kernel
theorem joint8 : Assembly.Transit.same ledgers 8 = true := by decide +kernel
theorem joint9 : Assembly.Transit.same ledgers 9 = true := by decide +kernel

theorem matching : ∀ d ∈ axes, Assembly.Transit.same ledgers d = true := by
  intro d hd
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact joint0
  · exact joint1
  · exact joint2
  · exact joint3
  · exact joint4
  · exact joint5
  · exact joint6
  · exact joint7
  · exact joint8
  · exact joint9

theorem routed : Assembly.Routes cert :=
  routes boxes_checked checked rfl traced matching

theorem ordered {F : Family} (sh : Shifted F) :
    Row cert (holes F) orderS cert.ord := by
  obtain ⟨xs,good,eq⟩ := routed
  have n : 0 ≤ Assembly.margin cert orderS cert.ord (holes F) := by
    rw [eq]
    rw [← zeroZ xs]
    apply zMono
    intro x hx
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr ((good x hx).rates sh)))
  exact Int.sub_nonneg.mp n
end EMC.U.Q1High
#print axioms EMC.U.Q1High.routed
#print axioms EMC.U.Q1High.ordered
#check EMC.U.Q1High.routed
#check EMC.U.Q1High.ordered
