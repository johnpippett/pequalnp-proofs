import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75271

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [13, 2]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.or, [21, 4]⟩, ⟨GateOp.and, [16, 9]⟩, ⟨GateOp.or, [22, 16]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275043 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75271

theorem PEqualNP.Outside.L_meta_75271 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275043 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75271.witness, PEqualNP.Outside.L_meta_75271.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75271.witness_represents⟩
