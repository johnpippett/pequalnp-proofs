import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74932

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [19, 9]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [21, 20]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [18, 22]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29083117 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74932

theorem PEqualNP.Outside.L_meta_74932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29083117 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74932.witness, PEqualNP.Outside.L_meta_74932.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74932.witness_represents⟩
