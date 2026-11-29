import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74938

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085167 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74938

theorem PEqualNP.Outside.L_meta_74938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085167 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74938.witness, PEqualNP.Outside.L_meta_74938.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74938.witness_represents⟩
