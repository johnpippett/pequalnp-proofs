import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70252

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.and, [18, 10]⟩, ⟨GateOp.or, [20, 17]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11871463 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70252

theorem PEqualNP.Outside.L_meta_70252 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11871463 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70252.witness, PEqualNP.Outside.L_meta_70252.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70252.witness_represents⟩
