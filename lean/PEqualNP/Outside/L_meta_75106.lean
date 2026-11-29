import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75106

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [19, 21]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33008869 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75106

theorem PEqualNP.Outside.L_meta_75106 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33008869 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75106.witness, PEqualNP.Outside.L_meta_75106.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75106.witness_represents⟩
