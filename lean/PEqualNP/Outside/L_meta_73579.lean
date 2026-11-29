import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73579

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [18, 11]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.not, [22]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755627 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73579

theorem PEqualNP.Outside.L_meta_73579 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755627 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73579.witness, PEqualNP.Outside.L_meta_73579.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73579.witness_represents⟩
