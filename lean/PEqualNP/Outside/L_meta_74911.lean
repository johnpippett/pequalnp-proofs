import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74911

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.and, [18, 0]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [7, 7]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.or, [17, 25]⟩, ⟨GateOp.or, [26, 10]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.and, [21, 27]⟩], 29⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081004 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74911

theorem PEqualNP.Outside.L_meta_74911 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081004 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74911.witness, PEqualNP.Outside.L_meta_74911.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74911.witness_represents⟩
