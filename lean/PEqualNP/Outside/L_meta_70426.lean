import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70426

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [20, 18]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029827 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70426

theorem PEqualNP.Outside.L_meta_70426 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029827 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70426.witness, PEqualNP.Outside.L_meta_70426.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70426.witness_represents⟩
