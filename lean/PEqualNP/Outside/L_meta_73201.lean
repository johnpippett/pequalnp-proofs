import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73201

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [20, 16]⟩, ⟨GateOp.or, [17, 21]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620327 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73201

theorem PEqualNP.Outside.L_meta_73201 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620327 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73201.witness, PEqualNP.Outside.L_meta_73201.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73201.witness_represents⟩
