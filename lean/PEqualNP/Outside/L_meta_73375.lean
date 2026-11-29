import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73375

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.not, [20]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624489 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73375

theorem PEqualNP.Outside.L_meta_73375 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624489 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73375.witness, PEqualNP.Outside.L_meta_73375.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73375.witness_represents⟩
