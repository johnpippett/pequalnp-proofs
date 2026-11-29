import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71910

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [15, 1]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561058 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71910

theorem PEqualNP.Outside.L_meta_71910 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561058 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71910.witness, PEqualNP.Outside.L_meta_71910.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71910.witness_represents⟩
