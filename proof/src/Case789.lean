import Case789Coverage
import Case789Outputs0
import Case789Outputs1
import Case789Outputs2
import Case789Outputs3
import Case789Outputs4
import Case789Outputs5
import Case789Outputs6
namespace EMC.U.Projection.Concrete.Case789
set_option maxHeartbeats 250000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem checked : cases789.all (observed (sevenAt 789)) = true := by
  simp only [cases789,List.all_append,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,t55,t56,t57,t58,t59,t60,t61,t62,t63,t64,t65,t66,t67,t68,t69,t70,t71,t72,t73,t74,t75,t76,t77,t78,t79,t80,t81,Bool.and_true]
theorem agrees : encodedSamples cases789 = (histogram 789 : Int) := by decide +kernel
theorem certified : matchesMap 789 = true := by
  apply beq_iff_eq.mpr
  change evaluate 7 (sevenAt 789) = (histogram 789 : Int)
  exact (sample_eq _ (seven_valid 789) covers checked).trans agrees
#print axioms certified
end EMC.U.Projection.Concrete.Case789
