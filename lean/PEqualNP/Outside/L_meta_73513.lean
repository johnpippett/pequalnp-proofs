import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73513

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.and, [20, 23]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724975 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73513

theorem PEqualNP.Outside.L_meta_73513 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724975 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73513.witness, PEqualNP.Outside.L_meta_73513.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73513.witness_represents⟩
