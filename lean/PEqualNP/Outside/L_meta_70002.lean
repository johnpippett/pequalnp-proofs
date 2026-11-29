import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70002

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [14, 19]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672803 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70002

theorem PEqualNP.Outside.L_meta_70002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672803 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70002.witness, PEqualNP.Outside.L_meta_70002.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70002.witness_represents⟩
