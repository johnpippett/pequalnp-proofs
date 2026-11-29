import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74965

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 9]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [0, 0]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [16, 23]⟩, ⟨GateOp.or, [17, 25]⟩, ⟨GateOp.not, [26]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317487 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74965

theorem PEqualNP.Outside.L_meta_74965 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317487 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74965.witness, PEqualNP.Outside.L_meta_74965.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74965.witness_represents⟩
