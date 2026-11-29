import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72042

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607851 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72042

theorem PEqualNP.Outside.L_meta_72042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607851 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72042.witness, PEqualNP.Outside.L_meta_72042.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72042.witness_represents⟩
