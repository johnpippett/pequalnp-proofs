import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70219

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803811 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70219

theorem PEqualNP.Outside.L_meta_70219 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803811 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70219.witness, PEqualNP.Outside.L_meta_70219.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70219.witness_represents⟩
