import Case50Coverage
import Case50Outputs0
import Case50Outputs1
import Case50Outputs2
import Case50Outputs3
namespace EMC.U.Projection.Concrete.Case50
set_option maxHeartbeats 250000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem checked : cases50.all (observed (sixAt 50)) = true := by
  simp only [cases50,List.all_append,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,Bool.and_true]
theorem agrees : encodedSamples cases50 = (histogram 50 : Int) := by decide +kernel
theorem certified : matchesMap 50 = true := by
  apply beq_iff_eq.mpr
  change evaluate 6 (sixAt 50) = (histogram 50 : Int)
  exact (sample_eq _ (six_valid 50) covers checked).trans agrees
#print axioms certified
end EMC.U.Projection.Concrete.Case50
