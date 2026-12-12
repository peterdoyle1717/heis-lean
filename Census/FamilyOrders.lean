import Census.BasisLattice

namespace Census.QC

theorem order_XShape (c i : Nat) (hc : 0 < c) :
    (allQC (XShape c i hc)).length = c^3 := by
  rw [length_allQC]
  simp only [XShape,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]

theorem order_BShape (c τ i : Nat) (hc : 0 < c) :
    (allQC (BShape c τ i hc)).length = 2*c^3 := by
  rw [length_allQC]
  simp only [BShape,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem order_XShapeGen (c r s i : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) :
    (allQC (XShapeGen c r s i α β hαβ hrs hc)).length = c^3*(r*r-s*s) := by
  rw [length_allQC]
  simp only [XShapeGen,XGenD,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem order_XShapeGenS (c r i : Nat) (s : Int) (α β : Int)
    (hαβ : α*(r:Int)+β*s=1) (hrs : s.natAbs < r) (hc : 0 < c) :
    (allQC (XShapeGenS c r i s α β hαβ hrs hc)).length =
      c^3*(r*r-s.natAbs*s.natAbs) := by
  rw [length_allQC]
  simp only [XShapeGenS,XGenDS,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem order_BShapeGen (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c) :
    (allQC (BShapeGen c r s i τ α β hαβ hs hrs hc)).length = c^3*(2*r*s) := by
  rw [length_allQC]
  simp only [BShapeGen,BGenD,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem order_BShapeGenMirror (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c) :
    (allQC (BShapeGenMirror c r s i τ α β hαβ hs hrs hc)).length = c^3*(2*r*s) := by
  rw [length_allQC]
  simp only [BShapeGenMirror,BGenD,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

end Census.QC
