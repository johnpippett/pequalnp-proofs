import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74917

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [12, 21]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.not, [22]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081057 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74917

theorem PEqualNP.Outside.L_meta_74917 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081057 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74917.witness, PEqualNP.Outside.L_meta_74917.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74917.witness_represents⟩
