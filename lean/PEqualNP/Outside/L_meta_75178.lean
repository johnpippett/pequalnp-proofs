import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75178

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [20, 21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33139941 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75178

theorem PEqualNP.Outside.L_meta_75178 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33139941 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75178.witness, PEqualNP.Outside.L_meta_75178.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75178.witness_represents⟩
