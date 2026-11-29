import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74824

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.not, [18]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26992111 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74824

theorem PEqualNP.Outside.L_meta_74824 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26992111 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74824.witness, PEqualNP.Outside.L_meta_74824.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74824.witness_represents⟩
