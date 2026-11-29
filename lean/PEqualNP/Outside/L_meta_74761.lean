import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74761

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.and, [15, 23]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983783 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74761

theorem PEqualNP.Outside.L_meta_74761 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983783 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74761.witness, PEqualNP.Outside.L_meta_74761.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74761.witness_represents⟩
