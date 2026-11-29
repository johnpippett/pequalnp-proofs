import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69912

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [15, 8]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_69912

theorem PEqualNP.Outside.L_meta_69912 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8658147 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69912.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69912.C], by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
