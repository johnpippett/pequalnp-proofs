import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75220

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [19, 2]⟩, ⟨GateOp.and, [22, 18]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.not, [23]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144231 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75220

theorem PEqualNP.Outside.L_meta_75220 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144231 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75220.witness, PEqualNP.Outside.L_meta_75220.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75220.witness_represents⟩
