import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75265

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33214063 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75265

theorem PEqualNP.Outside.L_meta_75265 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33214063 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75265.witness, PEqualNP.Outside.L_meta_75265.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75265.witness_represents⟩
