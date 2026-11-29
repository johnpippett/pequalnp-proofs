import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74949

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.not, [24]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [25, 26]⟩], 29⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30238447 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74949

theorem PEqualNP.Outside.L_meta_74949 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30238447 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74949.witness, PEqualNP.Outside.L_meta_74949.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74949.witness_represents⟩
