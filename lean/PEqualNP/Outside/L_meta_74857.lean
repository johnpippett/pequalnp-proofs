import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74857

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [24, 19]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [21, 26]⟩, ⟨GateOp.not, [28]⟩], 29⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106219 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74857

theorem PEqualNP.Outside.L_meta_74857 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106219 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74857.witness, PEqualNP.Outside.L_meta_74857.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74857.witness_represents⟩
