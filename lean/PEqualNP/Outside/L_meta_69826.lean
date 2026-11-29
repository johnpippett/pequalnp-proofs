import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69826

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_69826

theorem PEqualNP.Outside.L_meta_69826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7575715 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69826.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69826.C], by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
